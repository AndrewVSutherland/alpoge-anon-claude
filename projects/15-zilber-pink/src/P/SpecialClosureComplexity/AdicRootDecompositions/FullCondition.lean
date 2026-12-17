import P.SpecialClosureComplexity.AdicCongruenceSubgroups.IndexDivisors
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.DescPochhammerSpectrum

open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open Matrix Complex MvPolynomial
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA)
def T.EtaleCoordinatesCondition [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.SizedImpl Dt] (S : EvenAevalIdentityValuationData) : Prop := ∀ D₀, PlaceValuationIdentityCondition D₀ → ∀ n, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 D₀) (PureShimuraBounds.T.subringInProof_5 n)) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun c : ℕ => ∃ (r : Dt → ℕ → ℕ)
  (z : ∀ D M, MatrixMvPolynomialCondition D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, RankMatrixCondition D M w (z D M) ((X + 2) ^ c) ∧ ZsImpl D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, EtaleCoordinates D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', IsStarProjectionCondition D' → PrimeMatrixCondition D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition ((X + Real.log N + 2) ^ c) d ∧ ∀ α, PrimeMatrixCondition D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.OpensDifferentiableAtToMulData j ∧ KeepKeepData D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (aevalIff_2 α y)) (z D' M')
end PureShimura.InvariantKernel
end
set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity
open Matrix Complex NumberField Filter Topology
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 Eqv subringInProof ValuationLamCondition MatrixTranslateIsSymmPhaseCases)
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition)
open InvariantKernel (PlaceValuationIdentityCondition matrixInProof_8)
open E hiding NumberFieldPrimeCondition SubmoduleValuationSubringCondition ContainsSpecialLinearCardCondition_2 SubalgebraValuationPrimesCondition MatrixSubmoduleCondition_3 Ext ExtCondition AddSubgroupCondition_6 ExtSubringCondition ExtCondition_2 ExtSubmoduleFieldCondition_2 ratFuncAlgebraicClosure subringInProof_36 AlgEtaleCoordinatesCondition submoduleInProof_6 SubmoduleLiftCondition
open Top (CastAddCondition SubmoduleForAllDataCondition)
def T.SubringPullCondition [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.SizedImpl Dt] : Prop := ∀ D D' : Dt, PlaceValuationIdentityCondition D → PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 D) (PureShimuraBounds.T.subringInProof_5 D')) (PureShimuraBounds.T.mvPolynomialInProof_3 8) PureShimuraBounds.T.subringInProof_5 fun n : ℕ => ∀ j : ℕ, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 D) (PureShimuraBounds.T.subringInProof_5 D')) (PureShimuraBounds.T.subringInProof_5 j)) (PureShimuraBounds.T.mvPolynomialInProof_3 8) PureShimuraBounds.T.subringInProof_5 fun c : ℕ => ∀ y y' U U' t (B : ℕ) β e e' ψ (P : Polynomial ℚ),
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
end PureShimura.SpecialClosureComplexity
end
set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity
open Matrix Complex MvPolynomial
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 Eqv)
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition RankMatrixCondition PowLePowRightOneLeTwoCondition CardCondition)
open InvariantKernel (PlaceValuationIdentityCondition matrixInProof_8)
open E (snocLast CoreConditionGeneralPosition IntermediateFieldMatrixSubmoduleData IsAlgClosedCondition_2)
open AdelicGaloisAction (SubmoduleSpanCondition)
def T.MatrixDepGtCondition [PureShimuraBounds.T.Sc] : Prop := ∀ n s, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 n) (PureShimuraBounds.T.subringInProof_5 s)) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun c : ℕ => ∀ (D : Dt) w r (z : _ → Fin r → ℂ) (Δ N M m : ℕ) (x : Fin m → _) (δ : Fin m → Fin s → FlipCondition D.n ℚ),
  D.n ≤ n → RankMatrixCondition D 3 w z Δ → 0 < M → 3 * N ^ 2 ∣ M → (∀ i, x i ∈ D.X ∧ ∀ j, D.Hom D (δ i j) ∧ MvPolynomialIsHomogeneousCondition_2 N (δ i j) ∧ aevalIff_2 (δ i j) (x i) = x i) →
  (Function.Injective fun i => fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule (linearMapKer (δ i)) (x i))) →
  ∃ d : Fin m → ℕ, ∑ i, d i ≤ (Δ + M + 2) ^ c ∧ ∀ i, D.IntegralIdentityLogCondition (linearMapKer (δ i)) (x i) ∧ endInProof_3 D (D.subMembership M) (linearMapKer (δ i)) (x i) (d i)
def T.topInProof_5 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.SizedImpl Dt] : Prop := ∀ D : Dt, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 D) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun c : ℕ => ∀ x ∈ D.X, ∀ (a : MatrixMvPolynomialCondition D.n ℤ) (B : ℕ), AdelicGaloisAction.HdImpl D x (zeroLocusGt a) →
  ((∀ i, |a i| ≤ B) → ∃ G q m, AlgebraMapCondition_12 D a ((B + 2) ^ c) G q m) ∧ (|a ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ a| ≤ B → ∃ δ N, N ≤ (B + 2) ^ c ∧ D.Hom D δ ∧ MvPolynomialIsHomogeneousCondition_2 N δ ∧
    δ ∈ Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt a)} ∧ ∀ b, δ *ᵥ b = b ↔ ad D.L ℚ (zeroLocusGt a) *ᵥ b = 0)
end PureShimura.SpecialClosureComplexity
end
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
open L (MvPolynomialIsHomogeneousCondition)
def T.CharZeroCondition_5 [PureShimuraBounds.T.Sc] (𝔨 : ℕ) (P : ℕ → ℕ → ∀ {n : ℕ} (_ : LieLattice n) {K : Type} [Field K] [CharZero K], Val K → ℝ → Prop) : Prop :=
  ∀ c, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 c) 𝔨 PureShimuraBounds.T.subringInProof_5 fun C : ℕ => ∀ n (L : LieLattice n) (K : Type) [Field K] [CharZero K] (v : Val K) (b : ℝ), SubringLamCondition L v c b → P c C L v b
def T.FinrankValuationConditionCondition [PureShimuraBounds.T.Sc] : Prop := T.CharZeroCondition_5 (PureShimuraBounds.T.mvPolynomialInProof_3 1) fun c C n L K _ _ v b => ∀ h, Zd L c h → subringInProof v b h → ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K h},
  matrixInProof_25 v (b ^ C) π ∧ ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : MatrixMvPolynomialCondition n K))
def T.MvPolynomialSubgroupCondition_2 [PureShimuraBounds.T.Sc] : Prop := T.CharZeroCondition_5 (PureShimuraBounds.T.mvPolynomialInProof_3 1) fun _ C n L K _ _ v b => subgroupInProof_27 L K ≤ G L K ∧ (∀ y g (k : GL (Fin n) K), matrixInProof_7 L y g → MvPolynomialIsHomogeneousCondition L k.1 → matrixInProof_7 L (k.1 *ᵥ y) (k * g * k⁻¹)) ∧
  ∀ y, IsNilpotent (ad L K y) → ∃ g, matrixInProof_7 L y g ∧ matrixInProof_7 L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ b → subringInProof v r y → matrixInProof_25 v (b ^ C * r) (g.1 - 1)
def T.MvPolynomialSubringCondition_4 [PureShimuraBounds.T.Sc] : Prop := T.CharZeroCondition_5 (PureShimuraBounds.T.mvPolynomialInProof_3 2) fun c C _ L K _ _ v b => ∀ V h r, Zd L c h → subringInProof v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ b →
  (∀ m ∈ V ⊓ lo L (-h) (-1), subringInProof v r m → ∃ u, subfieldInProof_2 L v c V h (b ^ C * r) u ∧ u.1 *ᵥ h = h + m) ∧
  ∀ u, subfieldInProof_2 L v c V h r u → u ∈ subgroupInProof_27 L K ∧ matrixInProof_25 v (b ^ C * r) (u.1 - 1) ∧ subfieldInProof_2 L v c V h r u⁻¹ ∧ V.map u.1.mulVecLin = V ∧
    (∀ i, ∀ y ∈ lo L (-h) i, u.1 *ᵥ y - y ∈ lo L (-h) (i - 1)) ∧ ∀ r' u', subfieldInProof_2 L v c V h r' u' → u.1 *ᵥ h = u'.1 *ᵥ h → u = u'
def T.subalgebraInProof_13 [PureShimuraBounds.T.Sc] : Prop := T.CharZeroCondition_5 (PureShimuraBounds.T.mvPolynomialInProof_3 3) fun c C n L K _ _ v b => ∀ V h r (Q : ℤ → Submodule K (MatrixMvPolynomialCondition n K)) (I : Set ℤ), Zd L c h → subringInProof v b h →
  Lie.Sub L V → h ∈ V → 0 ≤ r → b ^ C * r < 1 → 0 ∈ I → (∀ i ∈ I, Q i ≤ V ∧ (∀ x ∈ Q 0, ∀ y ∈ Q i, ad L K x *ᵥ y ∈ Q i) ∧
    CondSuccCondition v r (Q i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K (Q i)) →
  ∃ u, subfieldInProof_2 L v c V h (b ^ C * r) u ∧ ∀ i ∈ I, (V ⊓ lo L h i).map u.1.mulVecLin = Q i
def T.MvPolynomialSubringCondition_2 [PureShimuraBounds.T.Sc] : Prop := T.CharZeroCondition_5 (PureShimuraBounds.T.mvPolynomialInProof_3 4) fun c C _ L K _ _ v b => ∀ V h h' r s, Zd L c h → subringInProof v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ s → s ≤ b →
  ((∀ a ∈ V, (∀ y ∈ V, ad L K a *ᵥ y = 0) → a = 0) → Zd L c h' → h' ∈ V → subringInProof v s (h' - h) → b ^ C * r < 1 →
    (∀ i, CondSuccCondition v r (V ⊓ lo L h' i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K ↥(V ⊓ lo L h' i)) →
    ∃ u u', subfieldInProof_2 L v c V h (b ^ C * r) u ∧ subfieldInProof_2 L v c V (-h) (b ^ C * s) u' ∧ h' = (u * u').1 *ᵥ h) ∧
  ∀ u u', subfieldInProof_2 L v c V h r u → subfieldInProof_2 L v c V (-h) s u' → h' = (u * u').1 *ᵥ h →
    ∀ i, CondSuccCondition v (b ^ C * r) (lo L h' i) (lo L h i) ∧ CondSuccCondition v (b ^ C * r) (lo L h i) (lo L h' i)
def T.ValuationSubringCondition_4 [PureShimuraBounds.T.Sc] (𝔨 : ℕ) (P : ℕ → ℕ → ∀ {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l},
    subInProof_13 L l c a β B δ w t → Prop) : Prop := ∀ c, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 c) 𝔨 PureShimuraBounds.T.subringInProof_5 fun C₀ : ℕ => ∀ C, C₀ ≤ C → PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 c) (PureShimuraBounds.T.subringInProof_5 C)) 𝔨 PureShimuraBounds.T.subringInProof_5 fun C' : ℕ => ∀ n (L : LieLattice n) (l : ℕ) [Fact l.Prime] a β B δ w t
  (d : subInProof_13 L l c a β B δ w t), P C C' d
def T.MatrixLieCondition [PureShimuraBounds.T.Sc] : Prop := T.ValuationSubringCondition_4 (PureShimuraBounds.T.mvPolynomialInProof_3 5) fun C _ _ L l _ c _ β _ δ w t d => ∀ k ∈ d.P C, ∃ m ∈ subgroupInProof_7 L l ⊓ comapIffValuation_2 {δ.1, w.1}, ∃ u,
  subfieldInProof_2 L (subIffIdeal l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u ∧ (m * u * t)⁻¹ * (k * t) ∈ d.K'
def T.MvPolynomialSubgroupCondition_28 [PureShimuraBounds.T.Sc] : Prop := T.ValuationSubringCondition_4 (PureShimuraBounds.T.mvPolynomialInProof_3 6) fun C C' _ L l _ _ a β B δ w t d => ¬ B → ∃ J, idealMvPolynomial_2 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) 1 J ∧
  l ^ a ≤ l ^ (C' * β) * J
def T.MvPolynomialSubgroupCondition_23 [PureShimuraBounds.T.Sc] : Prop := T.ValuationSubringCondition_4 (PureShimuraBounds.T.mvPolynomialInProof_3 2) fun _ _ _ L l _ _ _ _ B δ w t _ => B → t ∈ subgroupInProof_27 L ℚ_[l] ∧ ∃ s ∈ G L ℚ_[l] ⊓ comapIffValuation_2 {δ.1, w.1}, s * t * s⁻¹ = t⁻¹
def T.MvPolynomialSubgroupCondition_34 [PureShimuraBounds.T.Sc] : Prop := T.ValuationSubringCondition_4 (PureShimuraBounds.T.mvPolynomialInProof_3 5) fun C C' _ L l _ _ _ β B _ _ t d => B → ∀ k ∈ d.P C, ∀ g ∈ G L ℚ_[l], g.1 * d.e = d.e →
  t⁻¹ * g * k * t ∈ subgroupInProof_7 L l → Bd (subIffIdeal l) (l ^ (C' * β)) (t⁻¹ * k * t)
def T.AddSubgroupRowCondition [PureShimuraBounds.T.Sc] : Prop := T.ValuationSubringCondition_4 (PureShimuraBounds.T.mvPolynomialInProof_3 2) fun C C' n L l _ c a β B δ w t d => B → ∀ u,
  subfieldInProof_2 L (subIffIdeal l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u →
  let S := G L ℚ_[l] ⊓ comapIffValuation_2 {δ.1, w.1} ⊓ MulAction.stabilizer (SubsemiringDepSubringCondition n l) (↑(u * t) : SubsemiringDepSubringCondition n l ⧸ d.K')
  l ^ a ≤ l ^ (C' * β) * (subgroupInProof_7 L l).relIndex S ∧ ∀ s ∈ S, Bd (subIffIdeal l) (l ^ (C' * β)) (t⁻¹ * s * t)
def T.MvPolynomialCondition_6 [PureShimuraBounds.T.Sc] : Prop := T.ValuationSubringCondition_4 (PureShimuraBounds.T.mvPolynomialInProof_3 6) fun C C' _ L l _ _ a β B δ w t d => B → ∃ I J, idealMvPolynomial_2 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) I J ∧
  I * l ^ a ≤ l ^ (C' * β) * J
def T.MvPolynomialSubgroupCondition [PureShimuraBounds.T.Sc] : Prop := T.ValuationSubringCondition_4 (PureShimuraBounds.T.mvPolynomialInProof_3 2) fun C C' _ L l _ _ a β _ _ _ t d => ∀ k ∈ d.P C, (∀ k' ∈ d.P C, ∀ κ ∈ d.K', let g := (k * t) * κ * (k' * t)⁻¹
    Bd (subIffIdeal l) (l ^ (4 * a + C' * β)) g ∧ matrixInProof_25 (subIffIdeal l) (l ^ (C' * β)) (g.1 * (1 - d.e₁)) ∧ ∀ y ∈ lo L d.h' 0, subringInProof (subIffIdeal l) 1 y →
      ∃ y' ∈ lo L d.h' 0, subringInProof (subIffIdeal l) (l ^ (C' * β) / l ^ a) (g.1 *ᵥ y - y')) ∧
  ∀ y, ad L ℚ_[l] y * d.e = 0 → subringInProof (subIffIdeal l) 1 ((k * t)⁻¹.1 *ᵥ y) → subringInProof (subIffIdeal l) (l ^ (C' * β)) (d.t₀⁻¹.1 *ᵥ y)
end PureShimura.AdicIndexBounds
end
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix NumberField
open L (MvPolynomialIsHomogeneousCondition)
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open E (snocLast PushLamCondition)
open SpecialClosureComplexity (EvalElimCondition subgroupInProof_4 MatrixOverCondition DimFinrankCondition KeepKeepData SubalgebraEndIdemSupportIdentityData aevalIdentity_2 algebraMapIdentity_3)
open InvariantKernel (matrixInProof_8)
open W (IsStarProjectionCondition)
def T.UniformBoundsCondition [PureShimuraBounds.T.Sc] (𝔨 : ℕ) (P : ℕ → ℕ → ∀ {n n' : ℕ} {L : LieLattice n} (_ : LieLattice n') {K : Type} [Field K] [CharZero K] {T T' : Submodule K (MatrixMvPolynomialCondition n K)},
    MemLineSpanInclData L T → MemLineSpanInclData L T' → Val K → ℝ → FlipCondition n K → Matrix (Fin n') (Fin n) K → Prop) : Prop := ∀ n n', PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 n) (PureShimuraBounds.T.subringInProof_5 n')) 𝔨 PureShimuraBounds.T.subringInProof_5 fun c₀ : ℕ => ∀ c, c₀ ≤ c → PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 n) (PureShimuraBounds.T.subringInProof_5 n')) (PureShimuraBounds.T.subringInProof_5 c)) 𝔨 PureShimuraBounds.T.subringInProof_5 fun C : ℕ =>
  ∀ (L : LieLattice n) (L' : LieLattice n') (K : Type) [Field K] [CharZero K] T T' (R : MemLineSpanInclData L T) (R' : MemLineSpanInclData L T') (v : Val K) b e e' ψ,
    RangeIsAlgClosedCondition L' R v R' c b e e' ψ → P c C L' R R' v b e ψ
def T.ExpLieCondition [PureShimuraBounds.T.Sc] : Prop := T.UniformBoundsCondition (PureShimuraBounds.T.mvPolynomialInProof_3 1) fun c C _ _ L _ _ _ _ T _ R _ v b e ψ => R.subgroupInProof_3 v e ψ (b ^ C) ∧ R.subgroupInProof_3 v e e (b ^ C) ∧
  ∀ a ∈ T, Zd L c a → subringInProof v (b ^ C) a
def T.MvPolynomialLinearMapCondition [PureShimuraBounds.T.Sc] : Prop := T.UniformBoundsCondition (PureShimuraBounds.T.mvPolynomialInProof_3 4) fun c C _ _ L _ _ _ _ T T' _ _ v b e ψ => ∀ i j, b ^ C < v.ν (ψ i j) → ∃ a r, InjInjectivePadicValNatData L v c e ψ T a ∧ 0 < r ∧
  r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ let V := LinearMap.range e.mulVecLin
  let Q := fun a' => ∃ u u', subfieldInProof_2 L v c V a r u ∧ subfieldInProof_2 L v c V (-a) (b ^ C) u' ∧ a' = (u * u').1 *ᵥ a
  (∃ a' ∈ T', Q a') ∧ ∀ 𝒜, Is L v e ψ 𝒜 → ∀ g ∈ 𝒜, Q (g.1 *ᵥ a)
def T.IsAlgClosedDenCondition [PureShimuraBounds.T.Sc] : Prop := ∀ n, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 n) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun c₀ : ℕ => ∀ c, c₀ ≤ c → ∀ (L : LieLattice n) (K : Type) [Field K] [CharZero K] T (R : MemLineSpanInclData L T) (e : FlipCondition n K) μ a,
  (isKillingDistinct L K).det ≠ 0 → subringInProof_5 L e → R.submoduleInProof_25 e → μ ∈ T → Zd L 1 μ → e *ᵥ μ ≠ 0 → a ∈ T → a ≠ 0 → e *ᵥ a = a → Zd L c a →
  ∃ h x E F B, TotalDegreeValuationSubringCondition R T c e μ h x E F h B ∧ ∀ i, ∀ y ∈ wt L a i, e *ᵥ y = y → (i = 0 → y ∈ wt L h 0) ∧ (i ≤ 0 → y ∈ lo L h 0)
def T.MvPolynomialTotalDegreeCondition_3 [PureShimuraBounds.T.Sc] : Prop := T.UniformBoundsCondition (PureShimuraBounds.T.mvPolynomialInProof_3 5) fun c C _ _ L _ _ _ _ T T' R _ v b e ψ => ∀ μ ∈ T, Zd L 1 μ → e *ᵥ μ ≠ 0 → ∀ i j, b ^ C < v.ν (ψ i j) →
  ∃ h x E F hw B r, TotalDegreeValuationSubringCondition R T' c e μ h x E F hw B ∧ 0 < r ∧ r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ FiltrationStabilizerIndexBound L v T c e ψ h hw r
def T.MatrixSubringCondition_13 [PureShimuraBounds.T.Sc] : Prop := ∀ d, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 d) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun c : ℕ => ∀ (F : snocLast) [NumberField F] (N : ℕ), Module.finrank ℚ F ≤ d → 0 < N →
  {χ : ℂ | χ ∈ F ∧ IsIntegral ℤ (N * χ) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ χ‖ = 1}.encard ≤ (c * N.divisors.card ^ c : ℕ)
def T.MatrixTopCondition [PureShimuraBounds.T.Sc] : Prop := PureShimuraBounds.T.matrixInProof_7 .top (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun c : ℕ => ∀ f, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 f) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun H : ℕ => ∃ F : snocLast, subgroupInProof_3 H F ∧ FiniteDimensional ℚ F ∧ f ≤ Module.finrank ℚ F ∧
  (∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z) ∧ ∀ (l : ℕ) [Fact l.Prime] (v : valuationSubringInProof l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧
    ∀ σ, v.commuteInProof σ → ∃ τ ∈ s, ValuationAlgebraMapCondition F σ τ
def T.IntermediateFieldIsAlgClosed [PureShimuraBounds.T.Sc] : Prop := ∀ d, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 d) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun c : ℕ => ∀ (F K : snocLast) [NumberField F] [NumberField K] (S : Set ℂ) (H : ℕ), Module.finrank ℚ F ≤ d →
  F = IntermediateField.adjoin ℚ S → K ≤ F → (∀ z ∈ S, IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H) → (discr K).natAbs ≤ (H + 2) ^ c
def T.SubringNumberFieldCondition [PureShimuraBounds.T.Sc] : Prop := ∀ d, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 d) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun c : ℕ => ∀ (F : snocLast) [NumberField F] (q : ℕ) (𝓛 : Finset Nat.Primes) (a : Nat.Primes → ℕ)
  (v : ∀ l : Nat.Primes, valuationSubringInProof l), Module.finrank ℚ F ≤ d → 0 < q → (∀ l ∈ 𝓛, ¬ l.1 ∣ q) → ∃ (π : ℂ) (m : ℕ), π ∈ F ∧ 0 < m ∧
    m ≤ (q + (discr F).natAbs + 2) ^ c ∧ m.Coprime q ∧ IsIntegral ℤ ((π - 1) / q) ∧ ∀ l (σ : ℂ ≃+* ℂ) (k : ℕ),
      (k = a l ∧ l ∈ 𝓛 ∧ ∃ ρ, (v l).commuteInProof ρ ∧ ValuationAlgebraMapCondition F σ ρ) ∨ (k = 0 ∧ ¬ (l ∈ 𝓛 ∧ ∃ ρ, (v l).commuteInProof ρ ∧ ValuationAlgebraMapCondition F σ ρ)) →
        (v l).ν m ≤ (v l).ν (σ π) * l.1 ^ k ∧ (v l).ν (σ π) * l.1 ^ k ≤ 1
def T.MatrixSubringCondition_7 [PureShimuraBounds.T.Sc] : Prop := ∀ k : ℕ, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 k) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun c : ℕ => ∀ N : ℕ, 0 < N → N.divisors.card ^ k ≤ c * N ∧ 2 ^ N.primeFactors.card ≤ N.divisors.card
def T.PolynomialIsIntegralCondition [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.SizedImpl Dt] : Prop := ∀ D : Dt, IsStarProjectionCondition D → PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 D) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun c : ℕ => ∀ y U t (E : ℕ) x 𝔱 δ, DimFinrankCondition D y U t E x 𝔱 δ → ∃ (R : MemLineSpanInclData D.L (integralBound 𝔱)) (q : ℕ),
  q ≤ (E + 2) ^ c ∧ SubmoduleMatrixCondition x δ R (.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) q ∧ (minpoly ℚ δ).natDegree ≤ D.n ∧
    ∀ χ ∈ (minpoly ℚ δ).rootSet ℂ, IsIntegral ℤ (q * χ) ∧ ‖χ‖ = 1
def T.MatrixSubringCondition_8 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.SizedImpl Dt] : Prop := ∀ D : Dt, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 D) (PureShimuraBounds.T.mvPolynomialInProof_3 2) PureShimuraBounds.T.subringInProof_5 fun c : ℕ => ∀ y U t (B E q : ℕ) e x 𝔱 δ (R : MemLineSpanInclData D.L (integralBound 𝔱)) F, subgroupInProof_4 D y U t B → MatrixOverCondition D U e →
  DimFinrankCondition D y U t E x 𝔱 δ → SubmoduleMatrixCondition x δ R F q → R.submoduleInProof_25 e ∧ IntegralBoundLieCondition F e ∧ e.map star = e ∧ ∃ ε μ w q', q' ≤ (B + q + 2) ^ c ∧ intermediateFieldInProof_6 D U 𝔱 t e ε μ w q'
def T.RangeAlgebraMapCondition [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.SizedImpl Dt] : Prop := ∀ D D' : Dt, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 D) (PureShimuraBounds.T.subringInProof_5 D')) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun c : ℕ => PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 D') (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun H : ℕ => ∃ F₀ : snocLast, subgroupInProof_3 H F₀ ∧ FiniteDimensional ℚ F₀ ∧ (∀ z ∈ F₀, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F₀ ∧ star z = z) ∧
  ∀ y y' U U' β e e' ψ (N N' : ℕ), D.valuationPrimes U y → D'.valuationPrimes U' y' → KeepKeepData ψ U U' β e e' → D.MatrixSubmoduleCondition (aevalIdentity_2 D U) N → D'.MatrixSubmoduleCondition (aevalIdentity_2 D' U') N' →
    matrixInProof_9 D.L D'.L e e' ψ ∧ (∀ σ : ℂ ≃+* ℂ, ValuationAlgebraMapCondition F₀ σ (.refl ℂ) → e.map σ = e → ψ.map σ = ψ) ∧ ∀ T (R : MemLineSpanInclData D.L T), R.submoduleInProof_25 e →
      0 < c ∧ MatrixCastCondition (c * N ^ 2) e ∧ MatrixCastCondition (c * N' ^ 2) e'
end PureShimura.AdicIndexBounds
end
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix NumberField
open L (MvPolynomialIsHomogeneousCondition matrixInProof_21)
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open E (snocLast PushLamCondition)
open SpecialClosureComplexity (EvalElimCondition subgroupInProof_4 MatrixOverCondition DimFinrankCondition KeepKeepData SubalgebraEndIdemSupportIdentityData aevalIdentity_2 algebraMapIdentity_3 MatrixSubmoduleCondition_6 MvPolynomialEvalCondition_6 InlCondition MatrixSubmoduleCondition_5 MatrixZModCondition SubmoduleSubmoduleCondition SubmoduleEqvCondition SubalgebraInsertCondition LogCardCondition_3 submoduleInProof_31)
open InvariantKernel (matrixInProof_8 instValuationSubringMax PlaceValuationIdentityCondition)
open W (IsStarProjectionCondition PrimeMatrixCondition aevalIff_2 RankMatrixCondition matrixInProof_6)
def T.SubalgebraSubMembershipCondition [PureShimuraBounds.T.Sc] : Prop := ∀ n, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 n) (PureShimuraBounds.T.mvPolynomialInProof_3 2) PureShimuraBounds.T.subringInProof_5 fun c : ℕ => ∀ (D : Dt) k r (z : _ → Fin r → ℂ) (Δ N M I : ℕ) Γ (𝒢 : subalgebraInProof_2 D.n × subalgebraInProof_2 D.n → Set (subalgebraInProof_2 D.n)), D.n ≤ n →
  RankMatrixCondition D 3 k z Δ → MatrixZModCondition D Γ M → (∀ δ, (∀ g ∈ 𝒢 δ, g ∈ Q D ∧ δ.1 ≠ 1 ∧ (∀ a ∈ [δ.1, δ.2], a ∈ Q D ∧ MvPolynomialIsHomogeneousCondition_2 N a.1) ∧
          ∀ γ ∈ (D.subMembership 3).map existsIsUnitFactorial, γ * g ∈ 𝒢 (γ * δ.1 * γ⁻¹, γ * δ.2 * γ⁻¹)) ∧
    ∃ s : Finset (subalgebraInProof_2 D.n), s.card ≤ I ∧ ∀ g ∈ 𝒢 δ, ∃ a ∈ s, a⁻¹ * g ∈ Γ.map existsIsUnitFactorial) →
  SubmoduleSubmoduleCondition D Γ {y | ∃ δ, ∃ g ∈ 𝒢 δ, ∃ x ∈ D.X, aevalIff_2 δ.1.1 x = x ∧ aevalIff_2 δ.2.1 x = x ∧ y = aevalIff_2 g⁻¹.1 x} (I * (Δ + N + 2) ^ c)
def T.SubgroupAevalIffCondition [PureShimuraBounds.T.Sc] : Prop := ∀ n, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 n) (PureShimuraBounds.T.mvPolynomialInProof_3 3) PureShimuraBounds.T.subringInProof_5 fun c : ℕ => ∀ (D : Dt) k r (z : _ → Fin r → ℂ) (Δ N M : ℕ) δ w (g : subgroupInProof_12 D M δ w), D.n ≤ n → RankMatrixCondition D 3 k z Δ →
  δ ≠ 1 → ∀ x ∈ D.X, (∀ a ∈ [δ, w], a ∈ Q D ∧ MvPolynomialIsHomogeneousCondition_2 N a.1 ∧ aevalIff_2 a.1 x = x) →
  SubmoduleSubmoduleCondition D g.Γ {y | ∃ q ∈ g.subringMvPolynomial, y = aevalIff_2 q⁻¹.1 x} ((∏ l ∈ g.T, g.I l) * (Δ + N + 2) ^ c)
def T.NumberFieldSubringCondition_2 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.SizedImpl Dt] : Prop := ∀ D : Dt, IsStarProjectionCondition D → ∀ f, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 D) (PureShimuraBounds.T.subringInProof_5 f)) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun c : ℕ => ∀ (F : snocLast) [NumberField F] (ε : FlipCondition D.n ℂ), subringInProof_7 F → Module.finrank ℚ F ≤ f → IntegralBoundLieCondition F ε →
  ε * ε = ε → ε ≠ 0 → ε ∈ cenImpl D.L ℂ → (∀ ω ∈ cenImpl D.L ℂ, ∃ z : ℂ, ε * ω = z • ε) → ∃ (D₁ : Dt) (q : ℕ), D₁.n ≤ c ∧
    q ≤ ((discr F).natAbs + 2) ^ c ∧ Nonempty (Bc D D₁ F ε q)
def T.LieFullCondition [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.SizedImpl Dt] : Prop := ∀ D D' : Dt, IsStarProjectionCondition D → PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 D) (PureShimuraBounds.T.subringInProof_5 D')) (PureShimuraBounds.T.mvPolynomialInProof_3 3) PureShimuraBounds.T.subringInProof_5 fun c₀ : ℕ => ∀ c, c₀ ≤ c → ∀ f, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 D) (PureShimuraBounds.T.subringInProof_5 D')) (PureShimuraBounds.T.subringInProof_5 c)) (PureShimuraBounds.T.subringInProof_5 f)) (PureShimuraBounds.T.mvPolynomialInProof_3 3) PureShimuraBounds.T.subringInProof_5 fun n : ℕ => PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 D) (PureShimuraBounds.T.subringInProof_5 D')) (PureShimuraBounds.T.subringInProof_5 c)) (PureShimuraBounds.T.subringInProof_5 f)) (PureShimuraBounds.T.mvPolynomialInProof_3 3) PureShimuraBounds.T.subringInProof_5 fun C : ℕ => ∀ P : Polynomial ℚ, ∃ (K : snocLast) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ f ≤ Module.finrank ℚ K ∧ ∀ y U t (E : ℕ) x 𝔱 δ, minpoly ℚ δ = P → DimFinrankCondition D y U t E x 𝔱 δ →
    (discr K).natAbs ≤ (E + 2) ^ C ∧ ∀ y' U' (B : ℕ) β e e' ψ p p' x' divisorsInProof_3 δ' N, subgroupInProof_4 D y U t B → PushLamCondition D' U' y' →
      (∃ N ≤ B, D'.MatrixSubmoduleCondition (aevalIdentity_2 D' U') N) → KeepKeepData ψ U U' β e e' → p.Prime → p'.Prime → (p * p').Coprime 3 → SubalgebraEndIdemSupportIdentityData ψ p E δ →
      DimFinrankCondition D y U t E x' divisorsInProof_3 δ' → SubalgebraEndIdemSupportIdentityData ψ p' E δ' → MvPolynomialEvalCondition_6 D K e divisorsInProof_3 → IsLeast {N | MatrixSubmoduleCondition_6 ψ (p * p') N} N →
      ∃ q ≤ (B + E + p + p' + 2) ^ C, Nonempty (EmbeddingDimAddSubgroupToOverData ⟨y, x, x', U, 𝔱, divisorsInProof_3, t, U', β, e, e', ψ, p, p', N, K⟩ c q)
def T.DerivationSubringCondition [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.SizedImpl Dt] (𝔨 : ℕ) (P : ℕ → ∀ {D D' : Dt} {i : subalgebraInProof D D'} {c q : ℕ}, EmbeddingDimAddSubgroupToOverData i c q → Prop) : Prop := ∀ D D' : Dt, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 D) (PureShimuraBounds.T.subringInProof_5 D')) 𝔨 PureShimuraBounds.T.subringInProof_5 fun c₀ : ℕ => ∀ c, c₀ ≤ c → PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 D) (PureShimuraBounds.T.subringInProof_5 D')) (PureShimuraBounds.T.subringInProof_5 c)) 𝔨 PureShimuraBounds.T.subringInProof_5 fun C : ℕ =>
  ∀ (i : subalgebraInProof D D') q (s : EmbeddingDimAddSubgroupToOverData i c q), P C s
def T.SubalgebraFactorialCondition [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.SizedImpl Dt] : Prop := T.DerivationSubringCondition (PureShimuraBounds.T.mvPolynomialInProof_3 6) fun C _ _ i _ q s => i.N ≤ q ^ C ∨ ∃ τ : periodPair_4 s, i.N ≤ (q * τ.N) ^ C
def T.CharZeroIsAlgClosedCondition_3 [PureShimuraBounds.T.Sc] : Prop := ∀ c₁, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 c₁) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun C : ℕ => ∀ (D D' D₁ : Dt) (i : subalgebraInProof D D') c q q₁ (s : EmbeddingDimAddSubgroupToOverData i c q) (τ : periodPair_4 s) (b : Bc D D₁ i.F s.ε q₁) δ w δ₀,
  q * (2 * c₁).factorial * (isKillingDistinct D₁.L ℤ).det.natAbs ∣ q₁ → D₁.n + c ≤ c₁ → b.mvPolynomialInProof_6 w s.w.1 → b.mvPolynomialInProof_6 δ δ₀ → LstSubgroupCondition D.L τ.h s.u δ₀ →
  ∀ l ∈ τ.𝓛, ∀ β, C * q₁.factorization l ≤ β → (∀ ρ, (τ.v l).commuteInProof ρ → ValuationAlgebraMapCondition i.F ρ (.refl ℂ) → ValuationAlgebraMapCondition s.L ρ (.refl ℂ)) ∧
    ∃ (t₀ : _) (d : subInProof_13 D₁.L l c₁ (τ.a l) β τ.B (existsCastSubmatrix l δ) (existsCastSubmatrix l w) t₀), d.t₀ = t₀ ∧ b.SubmoduleParSubalgebraMatrixBindData (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x
def T.logBound_19 [PureShimuraBounds.T.Sc] : Prop := ∀ c₁, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 c₁) (PureShimuraBounds.T.mvPolynomialInProof_3 2) PureShimuraBounds.T.subringInProof_5 fun C : ℕ => ∀ (D D' D₁ : Dt) (i : subalgebraInProof D D') c q q₁ (s : EmbeddingDimAddSubgroupToOverData i c q) (τ : periodPair_4 s) (b : Bc D D₁ i.F s.ε q₁), q ∣ q₁ →
  D₁.n + c ≤ c₁ → Module.finrank ℚ i.F ≤ c₁ → (∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).commuteInProof ρ → ValuationAlgebraMapCondition i.F ρ (.refl ℂ) → ValuationAlgebraMapCondition s.L ρ (.refl ℂ)) →
  ∃ (δ w t : subalgebraInProof_2 D₁.n) (δ₀ : _) (m : ℕ), δ ≠ 1 ∧ b.mvPolynomialInProof_6 w s.w.1 ∧ b.mvPolynomialInProof_6 δ δ₀ ∧ LstSubgroupCondition D.L τ.h s.u δ₀ ∧ 0 < m ∧ m ≤ (q₁ + 2) ^ C ∧
    (∀ a ∈ [δ, w], a ∈ Q D₁ ∧ MvPolynomialIsHomogeneousCondition_2 (q₁ ^ C) a.1 ∧ aevalIff_2 a.1 (aevalIff_2 (idealEqTop ℚ b.ι) i.x) = aevalIff_2 (idealEqTop ℚ b.ι) i.x) ∧ t ∈ Q D₁ ⊓ comapIffValuation_2 {δ.1, w.1} ∧
    ∀ l : PrImpl, (l.1 ∣ i.p * i.p' → Bd (subIffIdeal l) 1 (existsCastSubmatrix l t)) ∧ (l ∉ τ.𝓛 → Bd (subIffIdeal l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (existsCastSubmatrix l t)) ∧ (l ∈ τ.𝓛 →
      Bd (subIffIdeal l) (‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ * l.1 ^ (2 * τ.a l)) (existsCastSubmatrix l t) ∧ ∀ β t₀ (d : subInProof_13 D₁.L l c₁ (τ.a l) β τ.B (existsCastSubmatrix l δ) (existsCastSubmatrix l w) t₀),
        b.SubmoduleParSubalgebraMatrixBindData (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x → Bd (subIffIdeal l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (d.t₀⁻¹ * existsCastSubmatrix l t))
def T.SubalgebraFinrankCondition_3 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.SizedImpl Dt] : Prop := ∀ D D' : Dt, ∀ c f, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 D) (PureShimuraBounds.T.subringInProof_5 c)) (PureShimuraBounds.T.subringInProof_5 f)) (PureShimuraBounds.T.mvPolynomialInProof_3 7) PureShimuraBounds.T.subringInProof_5 fun c₁ : ℕ => PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 D) (PureShimuraBounds.T.subringInProof_5 c)) (PureShimuraBounds.T.subringInProof_5 f)) (PureShimuraBounds.T.mvPolynomialInProof_3 7) PureShimuraBounds.T.subringInProof_5 fun C₀ : ℕ => ∀ C, C₀ ≤ C → PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.subringInProof_5 D) (PureShimuraBounds.T.subringInProof_5 c)) (PureShimuraBounds.T.subringInProof_5 f)) (PureShimuraBounds.T.subringInProof_5 C)) (PureShimuraBounds.T.mvPolynomialInProof_3 7) PureShimuraBounds.T.subringInProof_5 fun C' : ℕ => ∀ (i : subalgebraInProof D D') q (s : EmbeddingDimAddSubgroupToOverData i c q) (τ : periodPair_4 s),
  Module.finrank ℚ i.F ≤ f → ∃ (τ' : periodPair_4 s) (q₁ : ℕ), q₁ ≤ (q + 2) ^ C' ∧ τ.N ≤ q₁ ^ C' * τ'.N ∧ Nonempty (SubalgebraSubgroupFactorizationData τ' c₁ C C' q₁)
def T.FinrankConditionDimCondition [PureShimuraBounds.T.Sc] (𝔨 : ℕ) (x : PureShimuraBounds.T.EncArrTopEncData) (P : ℕ → ∀ {D D' : Dt} {i : subalgebraInProof D D'} {c q : ℕ} {s : EmbeddingDimAddSubgroupToOverData i c q} {τ : periodPair_4 s} {c₁ C C' q₁ : ℕ}, SubalgebraSubgroupFactorizationData τ c₁ C C' q₁ → Prop) : Prop :=
  ∀ c c₁, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.EncArrTopEncData.depGt x (PureShimuraBounds.T.subringInProof_5 c)) (PureShimuraBounds.T.subringInProof_5 c₁)) 𝔨 PureShimuraBounds.T.subringInProof_5 fun C₀ : ℕ => ∀ C C', C₀ ≤ C → PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.EncArrTopEncData.depGt (PureShimuraBounds.T.EncArrTopEncData.depGt x (PureShimuraBounds.T.subringInProof_5 c)) (PureShimuraBounds.T.subringInProof_5 c₁)) (PureShimuraBounds.T.subringInProof_5 C)) (PureShimuraBounds.T.subringInProof_5 C')) 𝔨 PureShimuraBounds.T.subringInProof_5 fun k : ℕ => ∀ (D D' : Dt) (i : subalgebraInProof D D') q (s : EmbeddingDimAddSubgroupToOverData i c q) (τ : periodPair_4 s) q₁ (κ : SubalgebraSubgroupFactorizationData τ c₁ C C' q₁), P k κ
end PureShimura.AdicIndexBounds
end
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix NumberField
open L (MvPolynomialIsHomogeneousCondition matrixInProof_21)
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open E (snocLast)
open SpecialClosureComplexity (algebraMapIdentity_3 InlCondition MatrixSubmoduleCondition_5 MatrixZModCondition SubmoduleSubmoduleCondition SubmoduleEqvCondition SubalgebraInsertCondition LogCardCondition_3 AtTopHQCondition SubringPullCondition)
open InvariantKernel (matrixInProof_8 instValuationSubringMax)
open W (aevalIff_2 matrixInProof_6)
def T.SubgroupEquivComapCondition [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.SizedImpl Dt] : Prop := T.DerivationSubringCondition (PureShimuraBounds.T.mvPolynomialInProof_3 1) fun C D _ i _ _ s => ∀ τ : periodPair_4 s, ∀ l ∈ τ.𝓛, ∀ (Γ : Type) [Group Γ] ρ ρ' (ϱ : Γ →* SubsemiringDepSubringCondition D.n l), DualCondition i ρ ρ' →
  StarIdentityConstantCoeffCondition ρ ϱ → let Γ₁ := (subgroupEquiv_4 τ l).comap ((matrixValuationSubring (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C
def T.MvPolynomialFactorizationCondition [PureShimuraBounds.T.Sc] : Prop := T.FinrankConditionDimCondition (PureShimuraBounds.T.mvPolynomialInProof_3 2) .top fun _ D _ _ _ _ _ τ _ C _ q₁ κ => ∀ l ∈ τ.𝓛, ∀ k ∈ mvPolynomialInProof_23 D.L (subIffIdeal l) (l.1 ^ (C * q₁.factorization l))⁻¹,
  matrixValuationSubring (τ.v l) k ∈ subgroupEquiv_4 τ l → ∀ k₁ ∈ G κ.D₁.L ℚ_[l], k₁.1 = κ.b.ext _ k.1 → k₁ ∈ κ.g.P l
def T.InlConditionSubgroupEquivCondition [PureShimuraBounds.T.Sc] : Prop := ∀ C₃ : ℕ, T.FinrankConditionDimCondition (PureShimuraBounds.T.mvPolynomialInProof_3 3) (PureShimuraBounds.T.subringInProof_5 C₃) fun k D _ i _ _ _ τ _ _ _ q₁ κ => ∃ 𝒢, (∀ R : Finset _, ↑R ⊆ κ.g.subringMvPolynomial →
    (∀ q ∈ κ.g.subringMvPolynomial, ∃ q' ∈ R, q'⁻¹ * q ∈ κ.g.Γ.map existsIsUnitFactorial) → SubalgebraInsertCondition κ.g.Γ κ.M (κ.b.algebraicIndependentEqZero R) 𝒢) ∧
  ∀ (Γ : Type) [Group Γ] ρ, InlCondition D ρ → (∀ l ∈ τ.𝓛, ∀ ϱ : Γ →* SubsemiringDepSubringCondition D.n l, StarIdentityConstantCoeffCondition ρ ϱ →
      let Γ₁ := (subgroupEquiv_4 τ l).comap ((matrixValuationSubring (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C₃) → ∃ Γ₁ : Subgroup Γ, Γ₁.index ≠ 0 ∧
    Γ₁.index ≤ (q₁ * i.N.divisors.card) ^ k ∧ ∀ g ∈ Γ₁, (ρ g (κ.M ^ 3)).map (Int.cast : ℤ → ZMod (κ.M ^ 3)) ∈ 𝒢
def T.AnalyticOnNhdMetricCondition_2 [PureShimuraBounds.T.Sc] : Prop := ∀ n, PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 n) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun c : ℕ => ∀ D : Dt, D.n ≤ n → ∀ y ∈ D.X, ∀ g : subalgebraInProof_2 D.n, D.Hom D g.1 →
  (instValuationSubringMax D y (aevalIff_2 g.1 y - y) ≤ 1 → ∀ j ≤ n, mvPowerSeriesDvdDiagonal D y (g ^ j) ≤ c) ∧ ∀ Z : ℕ, g ∈ (D.subMembership 3).map existsIsUnitFactorial →
    (Z + (isKillingDistinct D.L ℤ).det.natAbs + 2) ^ c * instValuationSubringMax D y (aevalIff_2 g.1 y - y) < 1 → ∃ a, IsNilpotent (ad D.L ℚ (zeroLocusGt a)) ∧
      ad D.L ℚ (zeroLocusGt a) ∈ Submodule.span ℚ {A | ∃ j ≤ n, A = (g ^ j).1} ∧ Z * instValuationSubringMax D y (isAdicCompleteIdeal (zeroLocusGt a)) < 1 ∧ (a = 0 → g = 1)
def T.SubringMatrixCondition_8 [PureShimuraBounds.T.Sc] : Prop := T.FinrankConditionDimCondition (PureShimuraBounds.T.mvPolynomialInProof_3 3) .top fun k D _ i _ _ s τ _ _ _ q₁ κ => ∀ q₂ a a', κ.subringInProof_7 q₂ a → κ.subringInProof_7 q₂ a' → ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
  ∀ l ∈ τ.𝓛, ∀ σ : ℂ ≃+* ℂ, let ξ := (τ.v l).ν (σ (s.R'.π j * κ.b.J' * matrixInProof_8 (a * a'⁻¹).1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' *
      matrixInProof_8 (a * a'⁻¹)⁻¹.1 * κ.b.J).trace * q₁ ^ k)
    ξ ≤ l.1 ^ (8 * τ.a l) ∧ ((¬ ∃ ρ, (τ.v l).commuteInProof ρ ∧ ValuationAlgebraMapCondition i.F σ ρ) → ξ ≤ 1 ∧
      (ValuationAlgebraMapCondition (s.L ⊔ s.L') σ (.refl ℂ) → ξ ≤ max (τ.r l) (l.1 ^ τ.a l)⁻¹))
def T.aevalIdentityEqArithmeticAction [PureShimuraBounds.T.Sc] : Prop := T.FinrankConditionDimCondition (PureShimuraBounds.T.mvPolynomialInProof_3 4) .top fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (q₂ H : ℕ) a a', κ.subringInProof_7 q₂ a → κ.subringInProof_7 q₂ a' →
  mvPowerSeriesDvdDiagonal κ.D₁ κ.x' (a * a'⁻¹) ≤ H → (q₁ + q₂ + H) ^ k < τ.N → κ.Pa (a * a'⁻¹).1
def T.MatrixEncardCondition [PureShimuraBounds.T.Sc] : Prop := T.FinrankConditionDimCondition (PureShimuraBounds.T.mvPolynomialInProof_3 2) .top fun k _ _ i _ _ _ _ _ _ _ _ κ => ∀ N : ℕ, 0 < N →
  {A | ∃ d ∈ Q κ.D₁, MvPolynomialIsHomogeneousCondition_2 N d.1 ∧ κ.Pa d.1 ∧ A = matrixInProof_8 d⁻¹.1 * κ.b.J * i.e}.encard ≤ ((2 * N.divisors.card) ^ k : ℕ)
def T.MonotoneCharZeroCondition [PureShimuraBounds.T.Sc] : Prop := T.FinrankConditionDimCondition (PureShimuraBounds.T.mvPolynomialInProof_3 3) .top fun k _ _ _ _ _ _ _ _ _ _ q₁ κ => ∀ (q₂ : ℕ) a y y', κ.subringInProof_7 q₂ a → y' = a.1 *ᵥ zeroLocusGt y →
  IsNilpotent (ad κ.D₁.L ℚ y') → κ.Pa (ad κ.D₁.L ℚ y') → (q₁ + q₂) ^ k * instValuationSubringMax κ.D₁ κ.x' (isAdicCompleteIdeal y') < 1 → y = 0
def T.FullCondition_2 [PureShimuraBounds.T.Sc] : Prop := T.FinrankConditionDimCondition (PureShimuraBounds.T.mvPolynomialInProof_3 5) .top fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (E Z r : ℕ) (R R' : Finset _), R' ⊆ R →
  κ.g.SubmoduleLiftCondition R' → (q₁ + E) ^ k < τ.N → (q₁ + E) ^ k ≤ Z → r * ((q₁ + E) * i.N.divisors.card) ^ k ≤ R'.card →
  SubmoduleEqvCondition κ.g.Γ κ.M (κ.b.algebraicIndependentEqZero R) i.p i.p' E Z r i.x'
end PureShimura.AdicIndexBounds
end
