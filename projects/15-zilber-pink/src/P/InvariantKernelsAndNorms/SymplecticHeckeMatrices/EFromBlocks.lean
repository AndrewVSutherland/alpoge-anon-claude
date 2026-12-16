import P.InvariantKernelsAndNorms.FixedLocusForms.SpanDifferentiableOn

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms
open Matrix Complex
open W hiding MvPolynomialSubringCondition_3 PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open InvariantKernel hiding SubsemiringDepCoprimeCondition LocMeasureCondition_3 AddSubgroupFamCondition AddSubgroupLinearIndependent HImageDisjointAckConditionCondition SubsemiringDepMatrixCondition_2
open SiegelModularVarieties (Pt matrixSymplecticGroup)

section
variable {D : Dt} {m : ℕ} (ρ : Fin D.n → FlipCondition m ℚ) (ψ a : FlipCondition m ℚ) (z : FlipCondition m ℝ)
def elimCard_3 (x : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition m ℝ := ∑ k, x k • matrixInProof_6 (ρ k)
def Lift (h : FlipCondition D.n ℝ) (A : FlipCondition m ℝ) : Prop := Aᵀ * matrixInProof_6 ψ * A = matrixInProof_6 ψ ∧ A * matrixInProof_6 a = matrixInProof_6 a * A ∧ ∀ x, A * elimCard_3 ρ x = elimCard_3 ρ (h *ᵥ x) * A
structure subsemiringMvPolynomial (y : MatrixMvPolynomialCondition D.n ℝ) (t : Fin 2 → FlipCondition D.n ℚ) (e : Fin 2 → FlipCondition m ℚ) (X : ℕ) (q : ℚ) : Prop where
  cut : IsStarProjectionCondition D ∧ y ∈ D.X ∧ |(isKillingDistinct D.L ℤ).det| ≤ X ∧ ∀ i, aevalIff_2 (t i) y = y
  pair : Pair D m ρ ψ a z t e ∧ a ≠ 0 ∧ ElimInrCondition_2 ρ ψ z y
  hcAnd : ∀ c : FlipCondition m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}
  cenImpl : ∀ i (c : FlipCondition m ℚ), c * a = a * c → (∀ x, t i *ᵥ x = x → c * ∑ k, x k • ρ k = (∑ k, x k • ρ k) * c) → c * e i = e i * c
  den : (∀ k, DenMatrixCondition X (ρ k)) ∧ DenMatrixCondition X ψ ∧ DenMatrixCondition X ψ⁻¹ ∧ DenMatrixCondition 1 a ∧ -(a * a).trace ≤ X ∧ ∀ i, DenMatrixCondition X (t i) ∧ DenMatrixCondition X (e i)
  totalDegreeEqTrace : 0 < q ∧ (∀ i, ∀ v ∈ D.pp y, aevalIff_2 (t i) v = v → (elimCard_3 ρ v ^ 2 * matrixInProof_6 (e i)).trace = q * instValuationSubringMax D y v) ∧
    ∀ v, |(elimCard_3 ρ v ^ 2).trace| ≤ X * instValuationSubringMax D y v
def SubmoduleParSubalgebraMatrixBindData {D₀ : Dt} {m₀ : ℕ} (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ρ₀ : Fin D₀.n → FlipCondition m₀ ℚ) (matrixInProof_953 a₀ : FlipCondition m₀ ℚ) (z₀ : FlipCondition m₀ ℝ)
    (e₀ : Fin 2 → FlipCondition m₀ ℚ) (e : Fin 2 → FlipCondition m ℚ) (X : ℕ) : Prop := ∃ (κ : Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀)) →ₐ[ℚ] FlipCondition m ℚ),
  (∀ b, κ b * a = a * κ b ∧ (DenMatrixCondition 1 b.1 → DenMatrixCondition X (κ b)) ∧ (∀ k, b.1 = ρ₀ k → κ b = ∑ i, ι i k • ρ i) ∧ (∀ i, b.1 = e₀ i → κ b = e i) ∧
    (∀ b', b.1ᵀ * matrixInProof_953 = matrixInProof_953 * b'.1 → (κ b)ᵀ * ψ = ψ * κ b') ∧ (b.1 = a₀ → κ b ∈ Algebra.adjoin ℚ {a} ∧
      ∀ P : Polynomial ℝ, z₀ = Polynomial.aeval (matrixInProof_6 a₀) P → z = Polynomial.aeval (matrixInProof_6 (κ b)) P)) ∧ m * D₀.n = m₀ * D.n
def subringInProof_7 (h : FlipCondition D.n ℝ) (e e' : FlipCondition m ℚ) : Prop := ∃ A, Lift ρ ψ a h A ∧ matrixInProof_6 e' * A = A * matrixInProof_6 e
def Jy (y : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition m ℝ := (2 : ℝ) • elimCard_3 ρ y + z
def ExpSymMatrixCondition_2 {k : ℕ} (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : FlipCondition m ℚ) (d : ℕ) : Prop := ∀ (N : ℕ) (g : FlipCondition m ℤ), 0 < N → 3 ∣ N →
  expSym (d * N) g 1 → (SubgroupZModCondition.isAlgebraicIff g)ᵀ * ψ * SubgroupZModCondition.isAlgebraicIff g = ψ → SubgroupZModCondition.isAlgebraicIff g * (1 - e) = 1 - e →
  (∀ c, matrixInProof_8 c ∈ CommuteIsHomogeneousCondition ρ a φ → e * c * e * SubgroupZModCondition.isAlgebraicIff g = SubgroupZModCondition.isAlgebraicIff g * (e * c * e)) → ∃ (G : FlipCondition m ℤ) (γ : memPts D.n), expSym N G 1 ∧ expSym N γ.1 1 ∧
    Lift ρ ψ a (matrixInProof_6 (isAlgebraicIff γ)) (matrixInProof_6 (SubgroupZModCondition.isAlgebraicIff G)) ∧ SubgroupZModCondition.isAlgebraicIff G * e = SubgroupZModCondition.isAlgebraicIff g * e ∧ (∀ c ∈ CommuteIsHomogeneousCondition ρ a φ, c * matrixInProof_8 (SubgroupZModCondition.isAlgebraicIff G) = matrixInProof_8 (SubgroupZModCondition.isAlgebraicIff G) * c) ∧
      ∃ γ', isAlgebraicIff γ * φ = φ * γ'
end
def MvPolynomialTotalDegreeCondition_13 (P : ℕ → ∀ (D : Dt) {m : ℕ}, (Fin D.n → FlipCondition m ℚ) → FlipCondition m ℚ → FlipCondition m ℚ → FlipCondition m ℝ → MatrixMvPolynomialCondition D.n ℝ → (Fin 2 → FlipCondition D.n ℚ) →
    (Fin 2 → FlipCondition m ℚ) → ℕ → ℚ → Prop) : Prop := ∀ n m, ∃ c : ℕ, ∀ (D : Dt) ρ ψ a z y t e X q, D.n ≤ n →
  subsemiringMvPolynomial (m := m) ρ ψ a z y t e X q → P c D ρ ψ a z y t e X q

def BaseVarArithmeticActionCondition : Prop := ∀ D₀ m₀ ρ₀ matrixInProof_953 a₀ z₀ y₀ t₀ e₀, CardSubMembershipCondition (D := D₀) (m := m₀) ρ₀ matrixInProof_953 a₀ y₀ z₀ t₀ e₀ → ElimInrCondition_2 ρ₀ matrixInProof_953 z₀ y₀ → ∀ n, ∃ (c : ℕ) (q : ℚ),
  ∀ D ι X t, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → ∃ m ρ ψ a z e, subsemiringMvPolynomial (m := m) ρ ψ a z (aevalIff_2 ι y₀) t e ((X + 2) ^ c) q ∧
    SubmoduleParSubalgebraMatrixBindData ρ ψ a z ι ρ₀ matrixInProof_953 a₀ z₀ e₀ e ((X + 2) ^ c)
def CardAlgOfSizeCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun c D m ρ ψ a z _ t e X _ => (∀ h ∈ subgroupInProof_4 D, ∃ A, Lift ρ ψ a h A) ∧ (∀ y ∈ D.X, ElimInrCondition_2 ρ ψ z y) ∧
  (∀ B α i, submonoidInProof_4 D B α → ∃ e', subringInProof_7 ρ ψ a (matrixInProof_6 α) (e i) e' ∧ DenMatrixCondition ((X + B + 2) ^ c) e' ∧ ∀ γ ∈ D.subMembership 3,
    isAlgebraicIff γ * α * t i * α⁻¹ = α * t i * α⁻¹ * isAlgebraicIff γ → subringInProof_7 ρ ψ a (matrixInProof_6 (isAlgebraicIff γ * α)) (e i) e') ∧
  ∀ γ ∈ D.subMembership 3, ∃ A : FlipCondition m ℤ, A.det ≠ 0 ∧ (ψ⁻¹ * (SubgroupZModCondition.isAlgebraicIff A)ᵀ * ψ * SubgroupZModCondition.isAlgebraicIff A).trace ≤ (X + 2) ^ c ∧ SubgroupZModCondition.isAlgebraicIff A * a = a * SubgroupZModCondition.isAlgebraicIff A ∧
    ∀ x, matrixInProof_6 (SubgroupZModCondition.isAlgebraicIff A) * elimCard_3 ρ x = elimCard_3 ρ (arithmeticAction γ x) * matrixInProof_6 (SubgroupZModCondition.isAlgebraicIff A)
def MatrixAevalIffCondition_3 : Prop := IsHomogeneousAevalCondition → PrimrecPrimrecRelCondition_2 → MemPtsSubMembershipCondition → ContainsSpecialLinearCardCondition_4 → SubsemiringDepMatrixCondition → SubsemiringDepCoprimeCondition → CardAlgOfSizeCondition
def MatrixAevalIffCondition_2 : Prop := ∀ D₀ m₀ ρ₀ matrixInProof_953 a₀ z₀ y₀ t₀ e₀, CardSubMembershipCondition (D := D₀) (m := m₀) ρ₀ matrixInProof_953 a₀ y₀ z₀ t₀ e₀ → ∃ η > 0, ∀ D ι X t m ρ ψ a z e q,
  PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → subsemiringMvPolynomial (m := m) ρ ψ a z (aevalIff_2 ι y₀) t e X q → SubmoduleParSubalgebraMatrixBindData ρ ψ a z ι ρ₀ matrixInProof_953 a₀ z₀ e₀ e X →
  ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, submonoidInProof_4 D B (α i) ∧ l i * α i = α i * t i ∧ subringInProof_7 ρ ψ a (matrixInProof_6 (α i)) (e i) (e' i)) →
    AevalIffSubgroupCondition D (aevalIff_2 ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
def AdjoinMatrixCondition : Prop := IsHomogeneousAevalCondition → SubmoduleMatrixAlgebraicCondition_2 → CardAlgOfSizeCondition → MatrixAevalIffCondition_2
def PrimrecPrimrecRelCondition {m : ℕ} (a : FlipCondition m ℚ) (u : Fin 2 → FlipCondition m ℝ) (j : FlipCondition m ℝ) (e : Fin 2 → FlipCondition m ℚ) : Prop :=
  (u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (matrixInProof_6 (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
    ∀ i v, matrixInProof_6 (e i) *ᵥ v = v → matrixInProof_6 (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v
def SubalgebraEndCondition_2 : Prop := MvPolynomialTotalDegreeCondition_13 fun _ D m ρ ψ a z y t e _ _ => (∀ v ∈ D.pp y, (∀ i, aevalIff_2 (t i) v = -v) → v = 0) → ∃ u : Fin 2 → FlipCondition m ℝ,
  (∀ i, u i ∈ Algebra.adjoin ℝ {matrixInProof_6 a} ∧ u i ^ 2 = -1) ∧ ∀ (h : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, h i ∈ subgroupInProof_4 D ∧ h i *ᵥ y = x ∧
    subringInProof_7 ρ ψ a (h i) (e i) (e' i)) → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree → PrimrecPrimrecRelCondition a u (Jy ρ z x) e'
def DetIrreducibleCondition : Prop := IsHomogeneousAevalCondition → CardAlgOfSizeCondition → SubalgebraEndCondition_2
def UniformUniformBoundsCondition : Prop := ∀ m, ∃ c : ℕ, ∀ (ψ a : FlipCondition m ℚ) (X : ℕ) (u : Fin 2 → FlipCondition m ℝ), ψᵀ = -ψ → ψ.det ≠ 0 → aᵀ * ψ + ψ * a = 0 →
  Irreducible (minpoly ℚ a) → DenMatrixCondition X ψ → DenMatrixCondition X ψ⁻¹ → DenMatrixCondition 1 a → -(a * a).trace ≤ X →
  (∀ i, u i ∈ Algebra.adjoin ℝ {matrixInProof_6 a} ∧ u i ^ 2 = -1) → (∃ Q : FlipCondition m ℝ, Q.PosDef ∧ (matrixInProof_6 a)ᵀ * Q = -(Q * matrixInProof_6 a)) →
  ∃ g ≤ m, ∃ (τ : Fin 2 → Pt g) (Z : Fin 2 → Set (matrixSymplecticGroup g ℤ)), (∀ i, τ i ∈ SiegelModularVarieties.pNeEval g ∧
    SiegelModularVarieties.ofRealIdentity (τ i) ∈ Submodule.span ℝ (SiegelModularVarieties.matrixInProof_33 '' Z i) ∧ ∀ A ∈ Z i, traceLeMul A ≤ (X + 2) ^ c ∧ SiegelModularVarieties.SubringIsHomogeneousOneData A ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
    ∀ (Q j : FlipCondition m ℝ) (e : Fin 2 → FlipCondition m ℚ) (B : ℕ), Q.PosDef → j * matrixInProof_6 a = matrixInProof_6 a * j → jᵀ * matrixInProof_6 ψ + matrixInProof_6 ψ * j = 0 →
      (∀ i, e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧ a * e i = e i * a ∧ DenMatrixCondition B (e i) ∧ j * matrixInProof_6 (e i) = matrixInProof_6 (e i) * j ∧
        j ^ 2 * matrixInProof_6 (e i) = -matrixInProof_6 (e i) ∧ Q * matrixInProof_6 (e i) = matrixInProof_6 ψ * j * matrixInProof_6 (e i)) → (e 0).rank = (e 1).rank →
      (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree → PrimrecPrimrecRelCondition a u j e →
      ∃ φ φ' : Matrix (Fin m ⊕ SiegelModularVarieties.idealMvPowerSeries_2 g) (Fin m ⊕ SiegelModularVarieties.idealMvPowerSeries_2 g) ℚ, TrdegOverCondition ((X + B + 2) ^ c) φ ∧ φ' * φ = fromBlocks (e 0) 0 0 1 ∧
        φ = fromBlocks (e 1) 0 0 1 * φ * fromBlocks (e 0) 0 0 1 ∧ φ.map Rat.cast * fromBlocks j 0 0 (SiegelModularVarieties.ofRealIdentity (τ 0)) =
          fromBlocks j 0 0 (SiegelModularVarieties.ofRealIdentity (τ 1)) * φ.map Rat.cast ∧ ((fromBlocks ψ 0 0 (-J (Fin g) ℚ))⁻¹ * φᵀ *
            fromBlocks ψ 0 0 (-J (Fin g) ℚ) * φ).trace ≤ (X + B + 2) ^ c
def PtsMatrixCondition : Prop := ∀ D₀ m₀ ρ₀ matrixInProof_953 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁, CardSubMembershipCondition (D := D₀) (m := m₀) ρ₀ matrixInProof_953 a₀ y₀ z₀ t₀ e₀ →
  MatrixRankEvalDistinctSpanData D₀ (t₀ i) H₀ φ₀ c₀ → CutOutInWeightImpl H₀ y' s₀ → MatrixRankEvalDistinctSpanData H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ CommuteIsHomogeneousCondition ρ₀ a₀ φ₀, b * matrixInProof_8 e₁ = matrixInProof_8 e₁ * b) →
  submonoidInProof_5 ρ₀ matrixInProof_953 a₀ (aevalIff_2 φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∀ n, ∃ c : ℕ, ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l' H' φ' z', D.n ≤ n →
    PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → subsemiringMvPolynomial (m := m) ρ ψ a z (aevalIff_2 ι y₀) t e X q → SubmoduleParSubalgebraMatrixBindData ρ ψ a z ι ρ₀ matrixInProof_953 a₀ z₀ e₀ e X → submonoidInProof_4 D X α →
    l * α = α * t i → subringInProof_7 ρ ψ a (matrixInProof_6 α) (e i) e' → MatrixRankEvalDistinctSpanData D l H φ (aevalIff_2 (α * ι) c₀) → DenMatrixCondition 1 φ → φ * ι' = α * ι * φ₀ → PrimeMatrixCondition H₀ H ι' X X →
    matrixInProof_7 H ι' s₀ s → KInProof H X (s j) l' → MatrixRankEvalDistinctSpanData H l' H' φ' z' → ∃ e'' d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ DenMatrixCondition d e'' ∧ e'' * e' = e'' ∧
      e'' * e'' = e'' ∧ e''ᵀ * ψ = ψ * e'' ∧ matrixInProof_8 e'' ∈ CommuteIsHomogeneousCondition ρ a (φ * φ') ∧ (∀ x, matrixZModIdentity ρ (matrixInProof_8 (φ * φ') *ᵥ x) * matrixInProof_8 e'' = 0 → x = 0) ∧
      ExpSymMatrixCondition_2 ρ ψ a (φ * φ') e'' d ∧ ∀ x ∈ subgroupRingAut H (matrixInProof_6 l'), ∀ b ∈ CommuteIsHomogeneousCondition ρ a (φ * φ'), matrixInProof_8 e'' * b * matrixInProof_8 e'' * matrixZModIdentity ρ (comapIdentity (aevalIff_2 φ x + aevalIff_2 (α * ι) c₀)) =
        matrixZModIdentity ρ (comapIdentity (aevalIff_2 φ x + aevalIff_2 (α * ι) c₀)) * (matrixInProof_8 e'' * b * matrixInProof_8 e'')
def ECondition_2 : Prop := ContainsSpecialLinearCardCondition_4 → IsFieldAdjoinCondition → CardAlgOfSizeCondition → PtsMatrixCondition
def ECondition : Prop := IsHomogeneousAevalCondition → PrimrecPrimrecRelCondition_2 → MemPtsSubMembershipCondition → ContainsSpecialLinearCardCondition_4 → SubsemiringDepMatrixCondition → SubsemiringDepCoprimeCondition → SubmoduleMvPolynomialCondition_2 → MatrixPosDefCondition_3 → BaseVarArithmeticActionCondition → CardAlgOfSizeCondition → MatrixAevalIffCondition_2 → SubalgebraEndCondition_2 → UniformUniformBoundsCondition → SubsemiringDepMatrixCondition_5 → PtsMatrixCondition → AddSubgroupSubgroupCondition

end PureShimura.FixedLocusForms
