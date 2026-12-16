import P.InvariantKernelsAndNorms.FixedLocusForms.SpanDifferentiableOn
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms
open Matrix Complex
open W hiding MvPolynomialSubringCondition_3 PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open InvariantKernel hiding SubsemiringDepCoprimeCondition LocMeasureCondition_3 AddSubgroupFamCondition AddSubgroupLinearIndependent HImageDisjointAckConditionCondition SubsemiringDepMatrixCondition_2
open SiegelModularVarieties (Pt matrixSymplecticGroup PrimesPminLogPminData)
section
variable (D : Dt) (y₀ : MatrixMvPolynomialCondition D.n ℝ) (t : Fin 2 → FlipCondition D.n ℚ) (η : ℝ) (Γ : Subgroup (memPts D.n)) (B T k : ℕ)
end
def DepGtMvPolynomialCondition (naturalInProof_36 : ℕ) (Sₜ : PureShimuraBounds.SizeBounds.EncArrTopEncData) (P : ℕ → ∀ D : Dt, ℕ → (Fin 2 → FlipCondition D.n ℚ) → Subgroup (memPts D.n) → ℕ → (ℕ → AddSubgroupDiffDifferentiableData D → Prop) → Prop) : Prop :=
  ∀ η > 0, CutOutInWeightTopCondition (naturalInProof_36 := naturalInProof_36) (Sₜ := (PureShimuraBounds.SizeBounds.idealMvPolynomial_2 η).depGt (Sₜ)) fun c D X y₀ t => ∀ Γ Y B, MatrixZModCondition D Γ Y → P c D (X + Y) t Γ B (NormedAddCommGroupNormedSpaceAddData D y₀ t η Γ B (B ^ c))
def MvPolynomialTopCondition_144 : Prop := DepGtMvPolynomialCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 48)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X t Γ B T => ∀ k Z f, c ≤ k → (X + k + Z + 2) ^ c ≤ B → T k f → ForAllDataFamCondition D t B k f 1 → ∃ u, mvPowerSeries_2 D Γ 1 k u ∧
  (∀ y ∈ D.X, idealEqLog D k u y ≤ c) ∧ ForAllDataInProof D t B fun i l y => SecNilIsNilpotentSecData D Z y → idealEqLog D k (u - f i l) y ≤ 1 / 2
theorem MvPolynomialTopCondition_144.toLexIdentity : MvPolynomialTopCondition_144  → ForAllDataCondition_4  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_144.coe : Coe (MvPolynomialTopCondition_144 ) (ForAllDataCondition_4 ) := ⟨MvPolynomialTopCondition_144.toLexIdentity⟩
def MvPolynomialTopCondition_163 : Prop := DepGtMvPolynomialCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 56)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X t Γ B T => ∀ k k₀ (κ : ℕ) f u₀, c ≤ k₀ → (X + k + k₀ + κ + 2) ^ c ≤ B → T k f → ForAllDataFamCondition D t B k f 1 →
  mvPowerSeries_2 D Γ 1 k₀ u₀ → (∀ y ∈ D.X, idealEqLog D k₀ u₀ y ≤ 1) → ∃ v, mvPowerSeries_2 D Γ 1 (k₀ + k) v ∧
    ForAllDataFamCondition D t B (k₀ + k) (fun i l => u₀ * f i l - v) (Real.exp (-κ))
theorem MvPolynomialTopCondition_163.toLexIdentity : MvPolynomialTopCondition_163  → ExpCondition_17  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_163.coe : Coe (MvPolynomialTopCondition_163 ) (ExpCondition_17 ) := ⟨MvPolynomialTopCondition_163.toLexIdentity⟩
def MvPolynomialTopCondition_154 : Prop := MvPolynomialTopCondition_144 → MvPolynomialTopCondition_40 → MvPolynomialTopCondition_163
def MvPolynomialTopCondition_117 : Prop := CutOutInWeightTopCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 24)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X _ t => ∀ B (Z k : ℕ) f, 0 < k → D.OpensDifferentiableAtToMulData f → ForAllDataInProof D t B fun _ l x => (∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D k f y ≤ 1) →
  SecNilIsNilpotentSecData D Z x → ∃ y ∈ subgroupRingAut D (matrixInProof_6 l), SecNilIsNilpotentSecData D ((X + 2) ^ c) y ∧ idealEqLog D k f x ≤ (X + Z + 2) ^ (c * k) * idealEqLog D k f y
theorem MvPolynomialTopCondition_117.toLexIdentity : MvPolynomialTopCondition_117  → ForAllDataMatrixCondition_3  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_117.coe : Coe (MvPolynomialTopCondition_117 ) (ForAllDataMatrixCondition_3 ) := ⟨MvPolynomialTopCondition_117.toLexIdentity⟩
def MvPolynomialTopCondition_97 : Prop := DepGtMvPolynomialCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 64)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X t Γ B T => ∀ k k₀ N (z : MatrixMvPolynomialCondition D.n ℝ → Fin N → ℂ) (f : Fin (N + 1) → AddSubgroupDiffDifferentiableData D), 0 < k → (X + 2) ^ c ≤ k₀ →
  (X + k + k₀ + 2) ^ c ≤ B → Span D D.X (mvPowerSeries_2 D Γ 1 (k₀ + k)) z → (∀ j, T k (f j) ∧ ForAllDataFamCondition D t B k (f j) 1) →
    ∃ a : Fin (N + 1) → ℂ, a ≠ 0 ∧ ForAllDataInProof D t B fun i l y => ∑ j, a j * f j i l y = 0
theorem MvPolynomialTopCondition_97.toLexIdentity : MvPolynomialTopCondition_97  → SpanForAllDataCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_97.coe : Coe (MvPolynomialTopCondition_97 ) (SpanForAllDataCondition ) := ⟨MvPolynomialTopCondition_97.toLexIdentity⟩
def MvPolynomialTopCondition_74 : Prop := DepGtMvPolynomialCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 72)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X t Γ B T => ∀ k f, (X + k + 2) ^ c ≤ B → T k f → ∃ u w v, mvPowerSeries_2 D Γ 1 k u ∧ w ≤ (X + k + 2) ^ c ∧
  rootsInProof D Γ w v ∧ ForAllDataInProof D t B fun i l y => v y ≠ 0 → u y = f i l y
theorem MvPolynomialTopCondition_74.toLexIdentity : MvPolynomialTopCondition_74  → LocMeasureCondition_3  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_74.coe : Coe (MvPolynomialTopCondition_74 ) (LocMeasureCondition_3 ) := ⟨MvPolynomialTopCondition_74.toLexIdentity⟩
def AddSubgroupMatrixCondition_7 : Prop := ∀ D₀ y₀ t₀, addSubgroupInProof_2 D₀ y₀ t₀ → PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.AevalMatrixCondition D₀ y₀ t₀) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 80) PureShimuraBounds.SizeBounds.subringInProof_5 fun (W : subgroupInProof D₀ t₀) => ∀ n, PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.AevalMatrixCondition D₀ y₀ t₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 80) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.AevalMatrixCondition D₀ y₀ t₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 80) PureShimuraBounds.SizeBounds.subringInProof_5 fun (q : ℚ) => PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.AevalMatrixCondition D₀ y₀ t₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 80) PureShimuraBounds.SizeBounds.idealMvPolynomial_2 fun (η : ℝ) => 0 < η ∧ ∀ D ι X t B, IsStarProjectionCondition D → D.n ≤ n →
  PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → ∃ g ≤ c, ∃ (α : Fin 2 → FlipCondition D.n ℚ → FlipCondition D.n ℚ)
    (r : Fin 2 → FlipCondition D.n ℚ → Fin D.n → matrixSymplecticGroup g ℚ) (τ : Fin 2 → FlipCondition D.n ℚ → MatrixMvPolynomialCondition D.n ℝ → Pt g),
    (∀ l T x, (∀ i, KInProof D B (t i) (l i)) → AevalIffSubgroupCondition D (aevalIff_2 ι y₀) t η T l x →
      ∃ φ, DetToRCondition ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) ∧ ∀ i l, KInProof D B (t i) l → submonoidInProof_4 D B (α i l) ∧
      l * α i l = α i l * t i ∧ submonoidEnd_2 D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧ (∀ γ ∈ D.subMembership 3, ∀ T y, aevalIff_2 l y = y → SecNilIsNilpotentSecData D T y →
        ∃ φ, DetToRCondition ((X + B + T + 2) ^ c) (τ i l y) (τ i (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹) (arithmeticAction γ y)) φ) ∧ ∀ H φ ι' s B' j l',
        MatrixRankEvalDistinctSpanData D l H φ (aevalIff_2 (α i l * ι) (W.c i)) → DenMatrixCondition 1 φ → φ * ι' = α i l * ι * W.φ i → PrimeMatrixCondition (W.H i) H ι' B' B' → matrixInProof_7 H ι' (W.s i) s →
        KInProof H B' (s j) l' → ∃ d ≤ (X + B + B' + 2) ^ c,
          SubmoduleLiftCondition D l (τ i l) D.subMembership ((fun x => aevalIff_2 φ x + aevalIff_2 (α i l * ι) (W.c i)) '' subgroupRingAut H (matrixInProof_6 l')) d
theorem AddSubgroupMatrixCondition_7.toLexIdentity : AddSubgroupMatrixCondition_7  → AddSubgroupSubgroupCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance AddSubgroupMatrixCondition_7.coe : Coe (AddSubgroupMatrixCondition_7 ) (AddSubgroupSubgroupCondition ) := ⟨AddSubgroupMatrixCondition_7.toLexIdentity⟩
def MvPolynomialSubringCondition_10 : Prop := ∀ q' : ℚ, MatrixSubringCondition_15 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 40)) (Sₜ := PureShimuraBounds.SizeBounds.subringInProof_5 q') fun c q D g l r τ B => ∀ l' (H : Dt) φ z, subgroupRingAut D (matrixInProof_6 l') ⊆ subgroupRingAut D (matrixInProof_6 l) → D.subsemiringDep D l' → l' * l' = 1 →
  DenMatrixCondition B l' → MatrixRankEvalDistinctSpanData D l' H φ z → DenMatrixCondition 1 φ → φᵀ * isKillingDistinct D.L ℚ * φ = q' • isKillingDistinct H.L ℚ →
    submonoidEnd_2 (g := g) H 1 (fun k => ∑ i, φ i k • r i) (fun x => τ (aevalIff_2 φ x + z)) ((B + 2) ^ c) (q * q')
theorem MvPolynomialSubringCondition_10.toLexIdentity : MvPolynomialSubringCondition_10  → MatrixSubsemiringDepCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialSubringCondition_10.coe : Coe (MvPolynomialSubringCondition_10 ) (MatrixSubsemiringDepCondition ) := ⟨MvPolynomialSubringCondition_10.toLexIdentity⟩
def MatrixSubringCondition_16 : Prop := ∀ n g, PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 g)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 48) PureShimuraBounds.SizeBounds.subringInProof_5 fun N => N > 0 ∧ ∀ (D : Dt) l r τ B q (p b : ℕ) 𝒥 (C : ℝ), D.n ≤ n → IsStarProjectionCondition D → submonoidEnd_2 (g := g) D l r τ B q → D.OpensDifferentiableAtToMulData 𝒥 →
  (∃ H φ z, MatrixRankEvalDistinctSpanData D l H φ z) → 0 < C → (∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ‖𝒥 y‖ ^ 2 * cardEqT D y ^ p = C * ((τ y).map im).det ^ b) → intermediateFieldInProof D l τ (N * p) (N * b) (𝒥 ^ N)
theorem MatrixSubringCondition_16.toLexIdentity : MatrixSubringCondition_16  → SubmonoidEndMatrixCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_16.coe : Coe (MatrixSubringCondition_16 ) (SubmonoidEndMatrixCondition ) := ⟨MatrixSubringCondition_16.toLexIdentity⟩
def SubsemiringDepMatrixCondition_6 : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, IsStarProjectionCondition D₀ → D₀.subsemiringDep D₀ t₀ → t₀ * t₀ = 1 → MatrixRankEvalDistinctSpanData D₀ t₀ H₀ φ₀ c₀ → ∀ n, PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 H₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 φ₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n))))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 64) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 H₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 φ₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n))))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 64) PureShimuraBounds.SizeBounds.subringInProof_5 fun (q' : ℚ) =>
  ∀ D ι X t B α l, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι (fun _ => t₀) (fun _ => t) → submonoidInProof_4 D B α → l * α = α * t → ∃ H φ ι',
    MatrixRankEvalDistinctSpanData D l H φ (aevalIff_2 (α * ι) c₀) ∧ DenMatrixCondition 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ PrimeMatrixCondition H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    φᵀ * isKillingDistinct D.L ℚ * φ = q' • isKillingDistinct H.L ℚ ∧ D.subsemiringDep D l ∧ l * l = 1 ∧ DenMatrixCondition ((X + B + 2) ^ c) l ∧
    (∀ Γ Y, MatrixZModCondition D Γ Y → ∃ Γ', MatrixZModCondition H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ ∈ Γ, isAlgebraicIff γ * l = l * isAlgebraicIff γ → ∃ γ', isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' ∧
      arithmeticAction γ (aevalIff_2 (α * ι) c₀) = aevalIff_2 (α * ι) c₀) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' ∧ isAlgebraicIff γ * l = l * isAlgebraicIff γ) ∧
    ∀ y ∈ H.X, ∀ T, (submoduleAddSubmonoid H T y → submoduleAddSubmonoid D ((X + B + T + 2) ^ c) (aevalIff_2 φ y + aevalIff_2 (α * ι) c₀)) ∧
      (submoduleAddSubmonoid D T (aevalIff_2 φ y + aevalIff_2 (α * ι) c₀) → submoduleAddSubmonoid H ((X + B + T + 2) ^ c) y)
theorem SubsemiringDepMatrixCondition_6.toLexIdentity : SubsemiringDepMatrixCondition_6  → SubsemiringDepMatrixCondition_5  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance SubsemiringDepMatrixCondition_6.coe : Coe (SubsemiringDepMatrixCondition_6 ) (SubsemiringDepMatrixCondition_5 ) := ⟨SubsemiringDepMatrixCondition_6.toLexIdentity⟩
def MatrixSubringCondition_12 : Prop := ∀ n (q' : ℚ), PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 q')) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) PureShimuraBounds.SizeBounds.subringInProof_5 fun (p : ℕ) => PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 q')) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) PureShimuraBounds.SizeBounds.subringInProof_5 fun (q : ℕ) => 0 < p ∧ 0 < q ∧ ∀ (D H : Dt) l φ z, D.n ≤ n → IsStarProjectionCondition D → D.subsemiringDep D l → l * l = 1 →
  MatrixRankEvalDistinctSpanData D l H φ z → φᵀ * isKillingDistinct D.L ℚ * φ = q' • isKillingDistinct H.L ℚ → (∀ f', H.OpensDifferentiableAtToMulData f' ↔ ∃ f, D.OpensDifferentiableAtToMulData f ∧ ∀ y ∈ H.X, f' y = f (aevalIff_2 φ y + z)) ∧
    ∃ j ∈ H.castGtDet, (fun y => (j y)⁻¹) ∈ H.castGtDet ∧ ∀ y ∈ H.X, ‖j y‖ ^ 2 * cardEqT H y ^ q = cardEqT D (aevalIff_2 φ y + z) ^ p ∧
      ∀ γ ∈ D.subMembership 3, ∀ γ', isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' → isAlgebraicIff γ * l = l * isAlgebraicIff γ →
        j (arithmeticAction γ' y) * D.castGt (adjoinEqA D γ) (aevalIff_2 φ y + z) ^ p = H.castGt (adjoinEqA H γ') y ^ q * j y
theorem MatrixSubringCondition_12.toLexIdentity : MatrixSubringCondition_12  → SubsemiringDepAevalIffCondition_3  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_12.coe : Coe (MatrixSubringCondition_12 ) (SubsemiringDepAevalIffCondition_3 ) := ⟨MatrixSubringCondition_12.toLexIdentity⟩
def MvPolynomialTopCondition_38 : Prop := MatrixDepGtCondition_4 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 104)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) addSubgroupInProof_2 PureShimuraBounds.SizeBounds.AevalMatrixCondition PureShimuraBounds.SizeBounds.subringInProof_5 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.subringInProof_4 M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ rootsInProof D (D.subMembership M) w' v ∧ ∀ l y, KInProof D B (t 0) l → aevalIff_2 l y = y → submoduleAddSubmonoid D B y → v y ≠ 0 → z y ≠ 0 →
      CardCondition ((X + M + w + B + 2) ^ c) (z y)
theorem MvPolynomialTopCondition_38.toLexIdentity : MvPolynomialTopCondition_38  → AddSubgroupLinearIndependent  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_38.coe : Coe (MvPolynomialTopCondition_38 ) (AddSubgroupLinearIndependent ) := ⟨MvPolynomialTopCondition_38.toLexIdentity⟩
def MvPolynomialTopCondition_90 : Prop := CutOutInWeightTopCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 56)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X y₀ _ => ∀ Γ Y k v, MatrixZModCondition D Γ Y → rootsInProof D Γ k v → ∃ α, submonoidInProof_4 D ((X + Y + k + 2) ^ c) α ∧ v (aevalIff_2 α y₀) ≠ 0
theorem MvPolynomialTopCondition_90.toLexIdentity : MvPolynomialTopCondition_90  → IsNoetherianRingSubmoduleCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_90.coe : Coe (MvPolynomialTopCondition_90 ) (IsNoetherianRingSubmoduleCondition ) := ⟨MvPolynomialTopCondition_90.toLexIdentity⟩
def MatrixSubringCondition_26 : Prop := ∀ n, PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 24) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (D D' : Dt) p (N : ℕ), D.n ≤ n → IsStarProjectionCondition D → IsStarProjectionCondition D' → PrimeMatrixCondition D' D p N N → |(isKillingDistinct D'.L ℤ).det| ≤ N →
  ∃ (q : ℕ) (j : MatrixMvPolynomialCondition D'.n ℝ → ℂ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ D'.OpensDifferentiableAtToMulData j ∧ (∀ y ∈ D'.X, j y ≠ 0) ∧ (∀ M w f, D.subringInProof_4 M w f →
    D'.subringInProof_4 (M * q) (D.n / D'.n * w) fun y => j y ^ w * f (aevalIff_2 p y)) ∧ ∀ M w r (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) Δ M' k f, RankMatrixCondition D M w z Δ →
      0 < M' → D'.subringInProof_4 M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (aevalIff_2 p y)
theorem MatrixSubringCondition_26.toLexIdentity : MatrixSubringCondition_26  → EvalInlCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_26.coe : Coe (MatrixSubringCondition_26 ) (EvalInlCondition ) := ⟨MatrixSubringCondition_26.toLexIdentity⟩
end PureShimura.FixedLocusForms
