import P.PureShimuraVarieties.LieLattices.CutOutInWeight
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open Matrix Complex MvPolynomial
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA)
section
variable (D : Dt)
variable {D} {m k : ℕ} (ρ : Fin D.n → FlipCondition m ℚ) (ψ a : FlipCondition m ℚ)
end
section
variable (D : Dt)
end
def MatrixDepGtCondition_4 (naturalInProof_36 : ℕ) (Sₜ : PureShimuraBounds.SizeBounds.EncArrTopEncData) (R : ∀ D : Dt, MatrixMvPolynomialCondition D.n ℝ → (Fin 2 → FlipCondition D.n ℚ) → Prop) (Z : ∀ D : Dt, MatrixMvPolynomialCondition D.n ℝ → (Fin 2 → FlipCondition D.n ℚ) → PureShimuraBounds.SizeBounds.EncArrTopEncData) {T : Type} (μ : T → PureShimuraBounds.SizeBounds.EncArrTopEncData) (Q : T → Prop)
    (P : ℕ → T → ∀ D : Dt, ℕ → MatrixMvPolynomialCondition D.n ℝ → (Fin 2 → FlipCondition D.n ℚ) → Prop) : Prop := ∀ D₀ y₀ t₀, R D₀ y₀ t₀ → ∀ n, PureShimuraBounds.SizeBounds.matrixInProof_7 ((Z D₀ y₀ t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt (Sₜ))) naturalInProof_36 PureShimuraBounds.SizeBounds.subringInProof_5 fun c => PureShimuraBounds.SizeBounds.matrixInProof_7 ((Z D₀ y₀ t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt (Sₜ))) naturalInProof_36 μ fun τ => Q τ ∧
  ∀ D ι X t, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → P c τ D X (aevalIff_2 ι y₀) t
abbrev CutOutInWeightTopCondition (naturalInProof_36 : ℕ) (Sₜ : PureShimuraBounds.SizeBounds.EncArrTopEncData) (P : ℕ → ∀ D : Dt, ℕ → MatrixMvPolynomialCondition D.n ℝ → (Fin 2 → FlipCondition D.n ℚ) → Prop) : Prop :=
  MatrixDepGtCondition_4 (naturalInProof_36 := naturalInProof_36) (Sₜ := Sₜ) CutOutInWeightImpl PureShimuraBounds.SizeBounds.ZcImpl (fun _ => .top) (fun _ : Unit => True) fun c _ => P c
def MatrixSubringCondition_3 (naturalInProof_36 : ℕ) (Sₜ : PureShimuraBounds.SizeBounds.EncArrTopEncData) (P : ℕ → Dt → ℕ → Prop) : Prop := ∀ n, PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt (Sₜ)) naturalInProof_36 PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (D : Dt) (X : ℕ), D.n ≤ n → IsStarProjectionCondition D → |(isKillingDistinct D.L ℤ).det| ≤ X → P c D X
def MvPolynomialTopCondition_73 : Prop := CutOutInWeightTopCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 40)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X y₀ _ => ∀ Z, ∀ h ∈ subgroupInProof_4 D, SecNilIsNilpotentSecData D Z (h *ᵥ y₀) → ∃ α, submonoidInProof_4 D ((X + Z + 2) ^ c) α ∧
  ∀ v, Z * instValuationSubringMax D (h *ᵥ y₀) ((matrixInProof_6 α - h) *ᵥ v) ≤ instValuationSubringMax D y₀ v
theorem MvPolynomialTopCondition_73.toLexIdentity : MvPolynomialTopCondition_73  → SubmoduleMatrixAlgebraicCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_73.coe : Coe (MvPolynomialTopCondition_73 ) (SubmoduleMatrixAlgebraicCondition ) := ⟨MvPolynomialTopCondition_73.toLexIdentity⟩
def MvPolynomialTopCondition_28 : Prop := MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 32)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X => ∀ (B : ℕ) (l : Fin 2 → FlipCondition D.n ℚ) x, 0 < B → (∀ i, D.subsemiringDep D (l i) ∧ DenMatrixCondition B (l i) ∧
  aevalIff_2 (l i) x = x) → SecNilIsNilpotentSecData D B x → ∃ x', submoduleAddSubmonoid D ((X + B + 2) ^ c) x' ∧ submoduleResidueField D (1 / B) x' x ∧ ∀ i, aevalIff_2 (l i) x' = x'
theorem MvPolynomialTopCondition_28.toLexIdentity : MvPolynomialTopCondition_28  → SubsemiringDepAevalIffCondition_2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_28.coe : Coe (MvPolynomialTopCondition_28 ) (SubsemiringDepAevalIffCondition_2 ) := ⟨MvPolynomialTopCondition_28.toLexIdentity⟩
def MvPolynomialTopCondition_30 : Prop := MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 24)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X => ∀ Γ Y B, MatrixZModCondition D Γ Y → ∃ s : Finset (FlipCondition D.n ℚ × MatrixMvPolynomialCondition D.n ℝ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ l x, D.subsemiringDep D l → DenMatrixCondition B l → aevalIff_2 l x = x → SecNilIsNilpotentSecData D B x → ∃ γ ∈ Γ, ∃ p ∈ s, p.1 * isAlgebraicIff γ = isAlgebraicIff γ * l ∧ aevalIff_2 p.1 p.2 = p.2 ∧
    submoduleResidueField D (1 / B) p.2 (arithmeticAction γ x)
theorem MvPolynomialTopCondition_30.toLexIdentity : MvPolynomialTopCondition_30  → BinaryPolynomialTopCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_30.coe : Coe (MvPolynomialTopCondition_30 ) (BinaryPolynomialTopCondition ) := ⟨MvPolynomialTopCondition_30.toLexIdentity⟩
def MvPolynomialTopCondition_40 : Prop := MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 32)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X => ∀ Γ Y l (B k κ : ℕ) f, MatrixZModCondition D Γ Y → D.subsemiringDep D l → l * l = 1 → DenMatrixCondition B l → 0 < k → mvPowerSeries_2 D Γ l k f →
  (∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D k f y ≤ 1) → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ¬ SecNilIsNilpotentSecData D ((X + Y + B + k + κ + 2) ^ c) y → idealEqLog D k f y ≤ Real.exp (-κ)
theorem MvPolynomialTopCondition_40.toLexIdentity : MvPolynomialTopCondition_40  → MatrixLieCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_40.coe : Coe (MvPolynomialTopCondition_40 ) (MatrixLieCondition ) := ⟨MvPolynomialTopCondition_40.toLexIdentity⟩
def MvPolynomialTopCondition_47 : Prop := MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 32)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X => ∀ (Z k : ℕ) y (b : ℂ) (ℓ : MatrixMvPolynomialCondition D.n ℂ →L[ℂ] ℂ), SecNilIsNilpotentSecData D Z y → (X + Z + 2) ^ c ≤ k → ‖b‖ ≤ 1 →
  (∀ v, ‖ℓ v‖ ^ 2 ≤ ‖star v ⬝ᵥ (D.summableGtExp y).map ofReal *ᵥ v‖) → ∃ f, D.subringInProof_4 3 k f ∧ (∀ x ∈ D.X, idealEqLog D k f x ≤ c) ∧
    ∀ x, submoduleResidueField D (1 / k) x y → ‖f x * D.castGt (AutomorphicForms.kroneckerMapEqTrace D y) x ^ k / √(AutomorphicForms.cardEqT D y ^ k) - b - ℓ (D.co y x)‖ ≤ 1 / k ^ 3
theorem MvPolynomialTopCondition_47.toLexIdentity : MvPolynomialTopCondition_47  → ConeCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_47.coe : Coe (MvPolynomialTopCondition_47 ) (ConeCondition ) := ⟨MvPolynomialTopCondition_47.toLexIdentity⟩
def MvPolynomialTopCondition_35 : Prop := MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 40)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X => ∀ M, 0 < M → 3 ∣ M → ∃ w r, 0 < w ∧ w ≤ (X + M + 2) ^ c ∧ ∃ z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ,
  (∀ i, D.subringInProof_4 M w (z · i)) ∧ ∀ k f, D.subringInProof_4 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
theorem MvPolynomialTopCondition_35.toLexIdentity : MvPolynomialTopCondition_35  → SubmoduleSubmoduleSubringCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_35.coe : Coe (MvPolynomialTopCondition_35 ) (SubmoduleSubmoduleSubringCondition ) := ⟨MvPolynomialTopCondition_35.toLexIdentity⟩
def MvPolynomialTopCondition_64 : Prop := MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 16)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D _ => ∀ M w (s : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D + 1) → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.subringInProof_4 M w (s · i)) →
  (∀ k f, D.subringInProof_4 M (w * k) f → Int D.X Set.univ k f s) → ∀ k, c * w ≤ k → ∀ y ∈ D.X, ∀ g, D.OpensDifferentiableAtToMulData g → ∃ f, D.subringInProof_4 M k f ∧ Bd D k f ∧
    f y = g y ∧ (∀ v, D.pm D.y₀ *ᵥ v = v → pderivEqTotalDegree D v f y = pderivEqTotalDegree D v g y) ∧
    ∀ x ∈ D.X, SiegelModularVarieties.IdealIndRenameBindData (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.subMembership M, x = arithmeticAction γ y
theorem MvPolynomialTopCondition_64.toLexIdentity : MvPolynomialTopCondition_64  → MvPolynomialSpanBoundCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_64.coe : Coe (MvPolynomialTopCondition_64 ) (MvPolynomialSpanBoundCondition ) := ⟨MvPolynomialTopCondition_64.toLexIdentity⟩
def MatrixSubringCondition_2 : Prop := ∀ D₀, IsStarProjectionCondition D₀ → ∀ n, PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 48) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ D ι X Γ Y k j (f : Fin j → MatrixMvPolynomialCondition D.n ℝ → ℂ), IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X →
  MatrixZModCondition D Γ Y → (∀ i, mvPowerSeries_2 D Γ 1 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ (X + 2) ^ c * Y * (k + 1) ^ existsFderivContDiff D
theorem MatrixSubringCondition_2.toLexIdentity : MatrixSubringCondition_2  → LieCardCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_2.coe : Coe (MatrixSubringCondition_2 ) (LieCardCondition ) := ⟨MatrixSubringCondition_2.toLexIdentity⟩
def MvPolynomialSubringCondition_14 : Prop := ∀ w₀, 0 < w₀ → CutOutInWeightTopCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 56)) (Sₜ := PureShimuraBounds.SizeBounds.subringInProof_5 w₀) fun c D X _ _ => ∀ M, 0 < M → 3 ∣ M → ∃ w, w₀ ∣ w ∧ ∀ r (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ),
  LinearIndependent ℂ (fun i (y : D.X) => z y i) → Span D D.X (D.subringInProof_4 M w) z → RankMatrixCondition D M w z ((X + M + 2) ^ c)
theorem MvPolynomialSubringCondition_14.toLexIdentity : MvPolynomialSubringCondition_14  → IsAlgClosedAlgCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialSubringCondition_14.coe : Coe (MvPolynomialSubringCondition_14 ) (IsAlgClosedAlgCondition ) := ⟨MvPolynomialSubringCondition_14.toLexIdentity⟩
def MvPolynomialTopCondition_29 : Prop := CutOutInWeightTopCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 56)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X _ t => ∀ Γ Y k B f, MatrixZModCondition D Γ Y → (X + Y + k + 2) ^ c ≤ B → mvPowerSeries_2 D Γ 1 k f →
  (∀ l y, KInProof D B (t 0) l → aevalIff_2 l y = y → submoduleAddSubmonoid D B y → f y = 0) → ∀ y ∈ D.X, f y = 0
theorem MvPolynomialTopCondition_29.toLexIdentity : MvPolynomialTopCondition_29  → EvalExpCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_29.coe : Coe (MvPolynomialTopCondition_29 ) (EvalExpCondition ) := ⟨MvPolynomialTopCondition_29.toLexIdentity⟩
def MvPolynomialTopCondition_44 : Prop := MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 56)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X => ∀ Γ Y k f, MatrixZModCondition D Γ Y → mvPowerSeries_2 D Γ 1 k f → (∀ y, submoduleAddSubmonoid D ((X + Y + k + 2) ^ c) y → f y = 0) →
  ∀ y ∈ D.X, f y = 0
theorem MvPolynomialTopCondition_44.toLexIdentity : MvPolynomialTopCondition_44  → FlipConditionCondition_2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_44.coe : Coe (MvPolynomialTopCondition_44 ) (FlipConditionCondition_2 ) := ⟨MvPolynomialTopCondition_44.toLexIdentity⟩
def MatrixSubringCondition_24 : Prop := ∀ m, PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 m) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 m) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) PureShimuraBounds.SizeBounds.subringInProof_5 fun (r : ℕ) => 0 < r ∧ ∀ (β : FlipCondition m ℤ) (N : ℕ), (∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x.im = 0 ∧
  0 < x.re ∧ x.re ≤ N) → ∃ (T : FlipCondition r (Polynomial ℤ)) (q : ℕ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ Tᵀ = T ∧
    (∀ i j, (T i j).natDegree ≤ c ∧ ∀ s, |(T i j).coeff s| ≤ (N + 2) ^ c) ∧
    (T * T).map (Polynomial.aeval β) = diagonal fun _ => q ^ 2 • β
theorem MatrixSubringCondition_24.toLexIdentity : MatrixSubringCondition_24  → SpectrumCastCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_24.coe : Coe (MatrixSubringCondition_24 ) (SpectrumCastCondition ) := ⟨MatrixSubringCondition_24.toLexIdentity⟩
def MatrixSubringCondition_28 : Prop := ∀ n, PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 48) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (D D' : Dt) (X : ℕ), D.n ≤ n → IsStarProjectionCondition D → IsStarProjectionCondition D' → |(isKillingDistinct D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : Dt, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, PrimeMatrixCondition D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.subsemiringDep D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, IsStarProjectionCondition p.1 ∧ p.1.n = D.n ∧ PrimeMatrixCondition D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, matrixInProof_7 p.1 p.2 t' t → KInProof D' B (t' 0) l' →
      aevalIff_2 l' y = y → submoduleAddSubmonoid D' B y → ∃ l, KInProof p.1 ((X + B + 2) ^ c) (t 0) l ∧ aevalIff_2 l (aevalIff_2 p.2 y) = aevalIff_2 p.2 y ∧
        submoduleAddSubmonoid p.1 ((X + B + 2) ^ c) (aevalIff_2 p.2 y)) ∧ ∃ j, D'.OpensDifferentiableAtToMulData j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, RankMatrixCondition p.1 M w z Δ →
        (∀ i, D'.subringInProof_4 M (e * w) fun y => j y ^ w * z (aevalIff_2 p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.subringInProof_4 M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (aevalIff_2 p.2 y)
theorem MatrixSubringCondition_28.toLexIdentity : MatrixSubringCondition_28  → ForAllDataIdealCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_28.coe : Coe (MatrixSubringCondition_28 ) (ForAllDataIdealCondition ) := ⟨MatrixSubringCondition_28.toLexIdentity⟩
end PureShimura.InvariantKernel
