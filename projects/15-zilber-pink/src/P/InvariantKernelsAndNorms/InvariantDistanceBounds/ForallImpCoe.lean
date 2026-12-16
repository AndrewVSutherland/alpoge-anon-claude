import P.InvariantKernelsAndNorms.InvariantDistanceBounds.InfDistIsBounded
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe4
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open Matrix Complex
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open Metric Filter Topology
def MatrixSubringCondition : Prop := ∀ n, PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (B : ℕ) (R : Set (MatrixMvPolynomialCondition n ℤ)), (∀ r ∈ R, ∀ i, |r i| ≤ B) → ∃ v : Fin n → MatrixMvPolynomialCondition n ℤ,
  (∀ j, (∀ i, |v j i| ≤ (B + 2) ^ c) ∧ ∀ r ∈ R, r ⬝ᵥ v j = 0) ∧ (∀ x : MatrixMvPolynomialCondition n ℝ, (∀ r ∈ R, cardIdentity_2 r ⬝ᵥ x = 0) →
    x ∈ Submodule.span ℝ (Set.range fun j => cardIdentity_2 (v j))) ∧ ∀ K : FlipCondition n ℤ, (∀ i j, |K i j| ≤ B) → Kᵀ = K →
    (∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (B + 2) ^ c ∧
      ∀ a : MatrixMvPolynomialCondition n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0
theorem MatrixSubringCondition.toLexIdentity : MatrixSubringCondition  → ContainsSpecialLinearCardCondition_4  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition.coe : Coe (MatrixSubringCondition ) (ContainsSpecialLinearCardCondition_4 ) := ⟨MatrixSubringCondition.toLexIdentity⟩
def MvPolynomialTopCondition_80 : Prop := MatrixSubringCondition_21 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D => ∀ x ∈ D.X, ∀ v, c * derivLogDeriv D x v ≤ 1 → ∃ x' ∈ D.X, derivLogDeriv D x x' ≤ c * derivLogDeriv D x v ∧
  (∀ y ∈ D.X, ad D.L ℝ v *ᵥ y = 0 ↔ y = x') ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x' *ᵥ w = 0
theorem MvPolynomialTopCondition_80.toLexIdentity : MvPolynomialTopCondition_80  → CharZeroFamCondition_2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_80.coe : Coe (MvPolynomialTopCondition_80 ) (CharZeroFamCondition_2 ) := ⟨MvPolynomialTopCondition_80.toLexIdentity⟩
def MatrixSubringCondition_34 : Prop := MvPolynomialTopCondition_10 → MvPolynomialTopCondition_8 → MatrixSubringCondition → MvPolynomialTopCondition_80 → MvPolynomialTopCondition_28
def MatrixSubringCondition_36 : Prop := MvPolynomialTopCondition_10 → MvPolynomialTopCondition_8 → MvPolynomialTopCondition_30
def MatrixSubringCondition_30 : Prop := ∀ (ι : Type) [Fintype ι], PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 (Fintype.card ι)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c₀ : ℕ) => ∀ C : ℕ, PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 (Fintype.card ι)).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 C)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) PureShimuraBounds.SizeBounds.subringInProof_5 fun (e : Fin c₀ → ℕ) => ∀ (τ : ℝ) (l : ι → ℝ), 0 < τ →
  ∃ (s : Fin c₀) (a : ι → ℤ) (φ : ι → ℝ), 0 < e s ∧ (∀ i, |l i - φ i| ≤ e s * τ) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∑ i, m i * φ i = 0) ∧ (0 < ∑ i, m i * a i → C * e s * τ ≤ ∑ i, m i * φ i)
theorem MatrixSubringCondition_30.toLexIdentity : MatrixSubringCondition_30  → InfDistCondition_3  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_30.coe : Coe (MatrixSubringCondition_30 ) (InfDistCondition_3 ) := ⟨MatrixSubringCondition_30.toLexIdentity⟩
def MatrixSubringCondition_9 : Prop := ∀ n, PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 24) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c₀ : ℕ) => ∀ C : ℕ, MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 24)) (Sₜ := (PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 C)) fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯,
  X + 2 ≤ T ∧ T ≤ (X + 2) ^ c ∧ ∃ y₁ h, subringMvPolynomial D T C y y₁ h
theorem MatrixSubringCondition_9.toLexIdentity : MatrixSubringCondition_9  → CardMatrixConditionCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_9.coe : Coe (MatrixSubringCondition_9 ) (CardMatrixConditionCondition ) := ⟨MatrixSubringCondition_9.toLexIdentity⟩
def MvPolynomialTopCondition_160 : Prop := MvPolynomialTopCondition_10 → MatrixSubringCondition_30 → MatrixSubringCondition_9
def MvPolynomialTopCondition_140 : Prop := MatrixSubringCondition_21 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D => ∀ T C y y₁ h t, c ≤ C → subringMvPolynomial D T C y y₁ h → StarCastGtCondition D (matrixInProof_6 t) → DenMatrixCondition T t → aevalIff_2 t y = y → aevalIff_2 t h = h
theorem MvPolynomialTopCondition_140.toLexIdentity : MvPolynomialTopCondition_140  → MatrixConditionMatrixCondition_2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_140.coe : Coe (MvPolynomialTopCondition_140 ) (MatrixConditionMatrixCondition_2 ) := ⟨MvPolynomialTopCondition_140.toLexIdentity⟩
def MvPolynomialTopCondition_58 : Prop := MatrixSubringCondition_21 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D => ∀ T C y y₁ h s τ κ, 0 < C → subringMvPolynomial D T C y y₁ h → Lie.subringInProof_4 D.L y₁ h (s := s) τ κ →
  (∀ j, C * Real.log T ≤ τ j) ∧ (∀ μ : ℝ, ∃ S : Set (MatrixMvPolynomialCondition D.n ℤ), (∀ v ∈ S, instValuationSubringMax D y₁ (cardIdentity_2 v) ≤ T ^ c) ∧
    ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν = Submodule.span ℝ (cardIdentity_2 '' S)) ∧
  (∃ b : D.IsCompactIndLinearIndependentYData, AutomorphicForms.MemTriSubalgebraGtAtTopData b y₁ (∑ j, κ j) ∧ ∀ j, instValuationSubringMax D y₁ (cardIdentity_2 (b.N j)) ≤ T ^ c) ∧ ∀ t, 0 < s → StarCastGtCondition D (matrixInProof_6 t) → t * t = 1 → DenMatrixCondition T t →
    aevalIff_2 t y₁ = y₁ → aevalIff_2 t h = h → ∃ (a : D.IsCompactIndLinearIndependentYData) (j : Fin a.m), aevalIff_2 t (cardIdentity_2 (a.N j)) = cardIdentity_2 (a.N j) ∧ T ^ C * instValuationSubringMax D y (cardIdentity_2 (a.N j)) ≤ T ^ c
theorem MvPolynomialTopCondition_58.toLexIdentity : MvPolynomialTopCondition_58  → MatrixConditionLieCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_58.coe : Coe (MvPolynomialTopCondition_58 ) (MatrixConditionLieCondition ) := ⟨MvPolynomialTopCondition_58.toLexIdentity⟩
def MvPolynomialTopCondition_13 : Prop := MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 32)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X => ∀ B l y, D.subsemiringDep D l → DenMatrixCondition B l → y ∈ subgroupRingAut D (matrixInProof_6 l) → ∃ y₁ ∈ subgroupRingAut D (matrixInProof_6 l),
  SecNilIsNilpotentSecData D ((X + B + 2) ^ c) y₁ ∧ ∀ Z, SecNilIsNilpotentSecData D Z y → derivLogDeriv D y₁ y ≤ (X + B + Z + 2) ^ c
theorem MvPolynomialTopCondition_13.toLexIdentity : MvPolynomialTopCondition_13  → SubsemiringDepMatrixCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_13.coe : Coe (MvPolynomialTopCondition_13 ) (SubsemiringDepMatrixCondition ) := ⟨MvPolynomialTopCondition_13.toLexIdentity⟩
def MvPolynomialTopCondition_134 : Prop := MvPolynomialTopCondition_10 → MatrixSubringCondition_9 → MvPolynomialTopCondition_140 → MvPolynomialTopCondition_13
def MvPolynomialTopCondition_126 : Prop := MatrixSubringCondition_21 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D => ∀ (a : D.IsCompactIndLinearIndependentYData) (j : Fin a.m) (s : ℝ), ∀ y ∈ D.X, 0 < s → c * s ^ 2 * instValuationSubringMax D y (cardIdentity_2 (a.N j)) ≤ 1 →
  ∃ (β : ℂ → MatrixMvPolynomialCondition D.n ℝ) (p : ℝ → ℝ), Tendsto p atTop atTop ∧ 1 / 2 ≤ p (-s) ∧
    (∀ f, D.OpensDifferentiableAtToMulData f → DifferentiableOn ℂ (fun z => f (β z)) {z | -2 * s < z.im}) ∧ ∀ z : ℂ, -2 * s < z.im →
      D.subringInProof_7 (a.subringExt (Pi.single j z)) y (β z) ∧ cardEqT D (β z) * ‖D.castGt (D.e2 (a.subringExt (Pi.single j z))) y‖ ^ 2 = p z.im * cardEqT D y
theorem MvPolynomialTopCondition_126.toLexIdentity : MvPolynomialTopCondition_126  → ContainsSpecialLinearElimCard_2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_126.coe : Coe (MvPolynomialTopCondition_126 ) (ContainsSpecialLinearElimCard_2 ) := ⟨MvPolynomialTopCondition_126.toLexIdentity⟩
def MvPolynomialTopCondition_123 : Prop := FlipClosedCondition → MatrixSubringCondition_9 → MvPolynomialTopCondition_140 → MvPolynomialTopCondition_58 → DifferentiableOnTendstoCondition → MvPolynomialTopCondition_126 → MvPolynomialTopCondition_40
def MvPolynomialTopCondition_88 : Prop := MatrixSubringCondition_21 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D => ∀ M a k h (C : ℝ), 0 < M → 3 ∣ M → D.OpensDifferentiableAtToMulData h → (∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) →
  c * (a + 1) ≤ k → D.subringInProof_4 M k (mvPolynomialInProof_2.powerSeriesEqTeichmuller D (D.subMembership M) k h) ∧ Bd D k (mvPolynomialInProof_2.powerSeriesEqTeichmuller D (D.subMembership M) k h) ∧ ∀ y ∈ D.X, ∀ v, D.pm D.y₀ *ᵥ v = v →
    HasSum (fun γ : D.subMembership M => pderivEqTotalDegree D v (AutomorphicForms.idealInProof D γ.1 k h) y) (pderivEqTotalDegree D v (mvPolynomialInProof_2.powerSeriesEqTeichmuller D (D.subMembership M) k h) y)
theorem MvPolynomialTopCondition_88.toLexIdentity : MvPolynomialTopCondition_88  → MatrixConditionSubringCondition_3  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_88.coe : Coe (MvPolynomialTopCondition_88 ) (MatrixConditionSubringCondition_3 ) := ⟨MvPolynomialTopCondition_88.toLexIdentity⟩
def MatrixSubringCondition_31 : Prop := ∀ D₀, IsStarProjectionCondition D₀ → ∀ n, PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 40) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ D ι X k j (f : Fin j → MatrixMvPolynomialCondition D.n ℝ → ℂ), IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X →
  (∀ i, D.subringInProof_4 3 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ (X + 2) ^ c * (k + 1) ^ (2 * existsFderivContDiff D + 1)
theorem MatrixSubringCondition_31.toLexIdentity : MatrixSubringCondition_31  → SubringLinearIndependentCondition_2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_31.coe : Coe (MatrixSubringCondition_31 ) (SubringLinearIndependentCondition_2 ) := ⟨MatrixSubringCondition_31.toLexIdentity⟩
def ForallImpCondition : Prop := FlipClosedCondition → ModelClosedConditionCondition → IsHomogeneousAevalCondition → MvPolynomialTopCondition_10 → MvPolynomialTopCondition_46 → SubmoduleMatrixAlgebraicCondition_2 → MvPolynomialTopCondition_13 → MvPolynomialTopCondition_40 → PolynomialEvalCondition → MvPolynomialTopCondition_47 → MvPolynomialTopCondition_30 → MatrixSubringCondition_31
end PureShimura.InvariantKernel
