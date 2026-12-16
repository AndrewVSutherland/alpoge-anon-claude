import P.SpecialClosureComplexity.HilbertFunctionBounds.TopCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity
open Matrix Complex Filter Topology Classical
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 Eqv subringInProof MatrixTranslateIsSymmPhaseCases)
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition)
open InvariantKernel (PlaceValuationIdentityCondition matrixInProof_8)
open E (snocLast DualCondition subfieldInProof_2 subringInProof_13 canonicalHeights_3 PushLamCondition TrdegOverCondition_2)
open PureShimura.Lie (IsUnitCondition colIdentity)
open PureShimura.Top (CastAddCondition SubmoduleForAllDataCondition)
variable (S : EvenAevalIdentityValuationData)

section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]
abbrev adjoinFiniteDimensional (n : ℕ) (K : Type) [Field K] := Submodule K (MatrixMvPolynomialCondition n K)
def wt (h : MatrixMvPolynomialCondition n K) (i : ℤ) : adjoinFiniteDimensional n K := Module.End.eigenspace (ad L K h).mulVecLin i
def rangeIdentity_2 (h : MatrixMvPolynomialCondition n K) : adjoinFiniteDimensional n K := ⨆ i, wt L h i
def inlEqMvPolynomial (V : adjoinFiniteDimensional n K) : adjoinFiniteDimensional n K := ⨅ b ∈ V, V.comap (ad L K b).mulVecLin
def IsComplToBilinCondition (I : adjoinFiniteDimensional n K) : Prop := Minimal (fun V => V ≠ ⊥ ∧ inlEqMvPolynomial L V = ⊤) I
def isMaximalIffAlgebraMap (I : adjoinFiniteDimensional n K) (a : MatrixMvPolynomialCondition n K) : Set (MatrixMvPolynomialCondition n K) := {s ∈ I | ad L K s ∈ Algebra.adjoin K {ad L K a}}
structure PlaceSubmoduleCondition (I minimalInProof_3 : adjoinFiniteDimensional n K) (a h : MatrixMvPolynomialCondition n K) (lieInProof_140 : adjoinFiniteDimensional n K) : Prop where
  grImpl : h ∈ I ∧ rangeIdentity_2 L h = ⊤ ∧ lieInProof_140 ≤ I ⊓ wt L h 0 ∧ lieInProof_140 ≠ I ∧ Lie.Sub L lieInProof_140
  le : minimalInProof_3 ≤ lieInProof_140 ⊔ ⨆ i > 0, wt L h i ∧ lieInProof_140 ≤ minimalInProof_3 ⊔ Submodule.span K (isMaximalIffAlgebraMap L I a) ⊔ ⨆ i > 0, wt L h i
  red : ∀ b ∈ lieInProof_140, (∀ b' ∈ lieInProof_140, b ⬝ᵥ isKillingDistinct L K *ᵥ b' = 0) → b = 0
  tor : (minpoly K (ad L K a)).Separable ∧ (∀ b, b ∈ isMaximalIffAlgebraMap L I a ↔ b ∈ lieInProof_140 ∧ colIdentity L K a b = 0) ∧
    isMaximalIffAlgebraMap L I a ⊆ Submodule.span K {s ∈ isMaximalIffAlgebraMap L I a | rangeIdentity_2 L s = ⊤}
def Pair (I : adjoinFiniteDimensional n K) (a : MatrixMvPolynomialCondition n K) (lieInProof_140 : adjoinFiniteDimensional n K) : Prop := ∃ x ∈ isMaximalIffAlgebraMap L I a, ¬ I ≤ rangeIdentity_2 L x ∧ ∃ 𝔰 ≤ I ⊓ rangeIdentity_2 L x, lieInProof_140 ≤ inlEqMvPolynomial L 𝔰 ∧
  ∃ Z ∈ 𝔰, Z ≠ 0 ∧ IsNilpotent (ad L K Z)
end
def CharZeroCondition_5 (P : ∀ {n : ℕ} (_ : LieLattice n) (K : Type) [Field K], adjoinFiniteDimensional n K → Prop) : Prop := ∀ n (L : LieLattice n) (K : Type) [Field K]
  [CharZero K] [IsAlgClosed K] I, (pts L).Nonempty → IsComplToBilinCondition L I → P L K I
def LieSubCondition_3 : Prop := CharZeroCondition_5 fun L K _ I => ∀ minimalInProof_3 < I, ∀ a ∈ minimalInProof_3, Lie.Sub L minimalInProof_3 → minimalInProof_3 ≠ ⊥ → (minpoly K (ad L K a)).Separable →
  (∀ b ∈ minimalInProof_3, (spectrum K (ad L K b)).ncard ≤ (spectrum K (ad L K a)).ncard) → ∃ h lieInProof_140, PlaceSubmoduleCondition L I minimalInProof_3 a h lieInProof_140
def ColIdentityCharpolyCondition : Prop := CharZeroCondition_5 fun {n} L K _ I => ∀ minimalInProof_3 a h lieInProof_140, PlaceSubmoduleCondition L I minimalInProof_3 a h lieInProof_140 → ∀ b ∈ minimalInProof_3, ∃ x ∈ isMaximalIffAlgebraMap L I a, ∀ (m : ℕ)
  (ρ : MatrixMvPolynomialCondition n K →ₗ[K] FlipCondition m K), (∀ u v, ρ (colIdentity L K u v) = ρ u * ρ v - ρ v * ρ u) → (ρ b).charpoly = (ρ x).charpoly
def OfFnProdCondition (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) {K : Type} [Field K] (ε : FlipCondition D.n K) (minimalInProof_3 : adjoinFiniteDimensional D.n K) : Prop := ∀ σ : ℂ ≃+* K,
  ∃ (s : ℕ) (Z : Fin s → MatrixMvPolynomialCondition D.n ℂ), (∀ i, ad D.L ℂ (Z i) ^ 3 = 0) ∧
    ε *ᵥ (σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • comapIdentity y))) ∈ minimalInProof_3
def SubgroupCondition (D : Dt) {K : Type} [Field K] (ε : FlipCondition D.n K) : Prop := ε * ε = ε ∧ (∀ a, ε * ad D.L K a = ad D.L K a * ε) ∧
  IsComplToBilinCondition D.L (LinearMap.range ε.mulVecLin)
abbrev intermediateFieldInProof_12 (l : ℕ) [Fact l.Prime] := PadicAlgCl l
def PrimeIntermediateFieldCondition_10 : Prop := ∀ (D : Dt) (l : ℕ) [Fact l.Prime] (ε : FlipCondition D.n (intermediateFieldInProof_12 l)) minimalInProof_3 a h lieInProof_140, ∀ y ∈ D.X, IsStarProjectionCondition D →
  (¬ ∃ g m, Nonempty (SymplecticEmbeddingZilberPink.UniformlyEncardCondition D.L D.y₀ g m)) → SubgroupCondition D ε → PlaceSubmoduleCondition D.L (LinearMap.range ε.mulVecLin) minimalInProof_3 a h lieInProof_140 → OfFnProdCondition D y ε minimalInProof_3 →
  Pair D.L (LinearMap.range ε.mulVecLin) a lieInProof_140

section
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def submoduleMatrixProjectiveVarieties (x : MatrixMvPolynomialCondition n ℚ) : MatrixMvPolynomialCondition n ℚ_[l] := fun i => x i
def idealSpan_2 {m : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℚ_[l] := α.map Rat.cast
def algebraMapMemV (ε : FlipCondition n (intermediateFieldInProof_12 l)) (V : Set (MatrixMvPolynomialCondition n ℚ_[l])) : adjoinFiniteDimensional n (intermediateFieldInProof_12 l) :=
  Submodule.span (intermediateFieldInProof_12 l) {b | ∃ a ∈ V, b = ε *ᵥ (algebraMap ℚ_[l] (intermediateFieldInProof_12 l) ∘ a)}
def adjugateMatrix (L : LieLattice n) (g : FlipCondition n ℚ_[l]) : Prop := IsUnitCondition L g ∧ MvPolynomialCardCondition_2 1 g ∧ MvPolynomialCardCondition_2 1 g⁻¹
def matrixInProof_40 (𝔥 : adjoinFiniteDimensional n ℚ_[l]) (m : ℕ) (g : FlipCondition n ℚ_[l]) : Prop := ∀ a ∈ 𝔥, ‖a‖ ≤ 1 → ∃ b ∈ 𝔥, ‖g *ᵥ a - b‖ ≤ (l : ℝ) ^ (-m : ℤ)
variable (D : Dt) (M : ℕ) (ε : FlipCondition D.n ℚ_[l])
def subfieldCanonicalHeights : Set (FlipCondition D.n ℚ) := {α ∈ subfieldInProof_2 D l M | MvPolynomialCardCondition_2 1 (ε + (1 - ε) * canonicalHeights_3 α) ∧ MvPolynomialCardCondition_2 1 (ε + (1 - ε) * canonicalHeights_3 α⁻¹)}
def lamInProof_5 (A : Set (FlipCondition n ℚ)) : Prop := ∃ j, ∀ α ∈ A, MvPolynomialIsHomogeneousCondition_2 (l ^ j) α
def GeneralPositionImpl (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧ lamInProof_5 (l := l) {α ∈ subfieldCanonicalHeights D M ε | aevalIff_2 α y = y} ∧
  ∀ U, D.valuationPrimes U y → U ≠ ⊥ → U ≠ ⊤ → lamInProof_5 (l := l) {α ∈ subfieldCanonicalHeights D M ε | U.map α.mulVecLin = U}
def ProjectiveVarietiesCondition_3 (g : FlipCondition D.n ℚ_[l]) : Prop := ∀ ω ∈ W.TrdegOverCondition_2 D, g * canonicalHeights_3 ω = canonicalHeights_3 ω * g
def valuationSubringInProof : Prop := SubgroupCondition D ε ∧ MvPolynomialCardCondition_2 1 ε
def NumberFieldSubringCondition : Prop := ∃ c : ℝ, ∀ 𝒞 : Subgroup (GL (Fin D.n) ℚ_[l]), (∃ R, ∀ g ∈ 𝒞, MvPolynomialCardCondition_2 R g.1) →
  (∀ g ∈ 𝒞, IsUnitCondition D.L g.1 ∧ ProjectiveVarietiesCondition_3 D g.1 ∧ MvPolynomialCardCondition_2 1 ((1 - ε) * g.1)) → ∃ β ∈ subfieldCanonicalHeights D M ε, ∀ g ∈ 𝒞, MvPolynomialCardCondition_2 c (canonicalHeights_3 β * g.1 * canonicalHeights_3 β⁻¹)
def InjInjectivePadicValNatData : Prop := ∃ h, ε *ᵥ h = h ∧ rangeIdentity_2 D.L h = ⊤ ∧ ∀ b, ε *ᵥ b = b → colIdentity D.L ℚ_[l] h b = 0 → b ∈ Submodule.span ℚ_[l]
  {v | ∃ ω ∈ W.TrdegOverCondition_2 D, ∃ s, rangeIdentity_2 D.L s = ⊤ ∧ colIdentity D.L ℚ_[l] h s = 0 ∧ (∀ b', colIdentity D.L ℚ_[l] h b' = 0 → colIdentity D.L ℚ_[l] s b' = 0) ∧ v = canonicalHeights_3 ω *ᵥ s}
end
def submoduleInProof_32 (D : Dt) (M : ℕ) (W : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop := SiegelModularVarieties.F.Subvariety D.X {f | ∃ k, D.subringInProof_4 M k f} W
def ValuationSubringCondition_4 (P : ∀ (D : Dt) (l : ℕ) [Fact l.Prime], ℕ → FlipCondition D.n ℚ_[l] → Prop) : Prop := ∀ (D : Dt) (l : ℕ) [Fact l.Prime] M ε,
  IsStarProjectionCondition D → 3 ≤ M → M.Coprime l → 3 ∣ M * l → valuationSubringInProof D ε → P D l M ε
def EncArrCondition : Prop := ∀ n (L : LieLattice n) (l : ℕ) [Fact l.Prime] (g : FlipCondition n ℚ_[l]), (pts L).Nonempty → adjugateMatrix L g → (∃ a, submoduleInProof_23 L g a) ∧
  ∀ a, submoduleInProof_23 L g a → ad L ℚ_[l] a ∈ Algebra.adjoin ℚ_[l] {g} ∧ (∀ a', submoduleInProof_23 L g a' → ∃ q : ℚ, 0 < q ∧ a' = (q : ℚ_[l]) • a) ∧
    (subringInProof_13 (l : ℝ)⁻¹ g 1 → g ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a})
def BinaryPolynomialTopCondition : Prop := ∀ n (L : LieLattice n) (l : ℕ) [Fact l.Prime] (𝔥 : adjoinFiniteDimensional n ℚ_[l]) (T : FlipCondition n ℚ_[l]), (pts L).Nonempty → IsUnitCondition L T →
  IsOfFinOrder T → 𝔥.map T.mulVecLin = 𝔥 → (∃ a, T *ᵥ a - a ∉ inlEqMvPolynomial L 𝔥) → ∀ r > 0, ∃ d c : ℕ, ∀ m,
    (∃ s : Finset (FlipCondition n ℚ_[l]), l ^ (m * (d + 1)) ≤ c * s.card ∧ ∀ g ∈ s, adjugateMatrix L g ∧ subringInProof_13 r g 1 ∧ ∀ g' ∈ s, matrixInProof_40 𝔥 m (g⁻¹ * g') → g = g') ∧
    ∃ s : Finset (FlipCondition n ℚ_[l]), s.card ≤ c * l ^ (m * d) ∧ ∀ g, adjugateMatrix L g → g * T = T * g → ∃ g' ∈ s, adjugateMatrix L g' ∧ matrixInProof_40 𝔥 m (g'⁻¹ * g)
def SubalgebraForAllDataCondition_5 : Prop := ChevalleyGroups.ForAllDataInProof fun H _ _ => ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K], ∃ c : ℝ, ∀ g, IsUnitCondition H.L g →
  ∃ a b, ∃ t ∈ ChevalleyGroups.T H (⊤ : Subring K), IsUnitCondition H.L a ∧ IsUnitCondition H.L b ∧ g = a * t * b ∧ MvPolynomialCardCondition_2 c a ∧ MvPolynomialCardCondition_2 c b
def SubgroupZModSubsemiringDepCondition : Prop := ValuationSubringCondition_4 fun D _ _ M ε => CastAddCondition D ∨ (∃ D₀ ι X, CastAddCondition D₀ ∧ PrimeMatrixCondition D₀ D ι 1 X) → InjInjectivePadicValNatData D ε → NumberFieldSubringCondition D M ε
def ContainsSpecialLinearCardCondition : Prop := ∀ (D : Dt) M 𝒲 τ, IsStarProjectionCondition D → 0 < M → 3 ∣ M → AdelicGaloisAction.submoduleResidueField D M 𝒲 → 𝒲.Nonempty → D.subsemiringDep D τ → (∃ x ∈ D.X, aevalIff_2 τ x = x) →
  ¬ IsOfFinOrder τ → aevalIff_2 τ '' 𝒲 ⊆ 𝒲 → 𝒲 = D.X
def SubgroupZModLamCondition : Prop := ValuationSubringCondition_4 fun D l _ M ε => ∀ j 𝒲, AdelicGaloisAction.submoduleResidueField D (M * l ^ (j + 1)) 𝒲 → 𝒲.Nonempty → 𝒲 ≠ D.X →
  lamInProof_5 (l := l) {α ∈ subfieldCanonicalHeights D M ε | aevalIff_2 α '' 𝒲 ⊆ 𝒲}
def NatAbsCondition_2 : Prop := ValuationSubringCondition_4 fun D l _ M ε => ∀ y j W, GeneralPositionImpl D M ε y → submoduleInProof_32 D (M * l ^ (j + 1)) W → y ∈ W → W ≠ D.X →
  lamInProof_5 (l := l) {α ∈ subfieldCanonicalHeights D M ε | ∃ j' W', submoduleInProof_32 D (M * l ^ (j + 1 + j')) W' ∧ fixedFieldMemIcc (D.subMembership (M * l ^ (j + 1))) W' = W ∧ aevalIff_2 α '' W' ⊆ W}
def OneCardCondition : Prop := ValuationSubringCondition_4 fun D l _ M ε => NumberFieldSubringCondition D M ε → ∃ c : ℕ, ∀ y j j' W W' (A : Finset (FlipCondition D.n ℚ)), GeneralPositionImpl D M ε y →
  submoduleInProof_32 D (M * l ^ (j + 1)) W → submoduleInProof_32 D (M * l ^ (j + 1 + j')) W' → fixedFieldMemIcc (D.subMembership (M * l ^ (j + 1))) W' = W → y ∈ W → W ≠ D.X →
  (∀ α ∈ A, α ∈ subfieldCanonicalHeights D M ε ∧ aevalIff_2 α '' W' ⊆ W ∧ ∀ β ∈ A, MvPolynomialIsHomogeneousCondition_2 1 (α * β⁻¹) → α = β) → ∃ k₀ > 0, ∃ C, ∀ k C',
    ∃ m, A.card * k ^ SiegelModularVarieties.F.dim D.X {f | ∃ k, D.subringInProof_4 (M * l ^ (j + 1)) k f} W ≤ c * m ∧
      (k₀ ∣ k + C' → C ≤ C' → hgeImpl (finiteDimensionalAdjoin D (D.subMembership (M * l ^ (j + 1))) (k + C')) W m)
def latticeSubgroup : Prop := ValuationSubringCondition_4 fun D l _ M ε => ∀ (Z : MatrixMvPolynomialCondition D.n ℚ_[l]) w₀ r (z : _ → Fin r → ℂ) Δ, W.RankMatrixCondition D 3 w₀ z Δ → NumberFieldSubringCondition D M ε → ε *ᵥ Z = Z →
  Z ≠ 0 → IsNilpotent (ad D.L ℚ_[l] Z) → ∃ c : ℕ, ∀ y w f (B : ℕ), GeneralPositionImpl D M ε y → D.subringInProof_4 3 w f → (∃ b ∈ D.X, f b ≠ 0) →
    (∀ (s : ℚ_[l]), ∀ α ∈ subfieldInProof_2 D l M, ‖s‖ ≤ l ^ B → subringInProof_13 1 (canonicalHeights_3 α * IsNilpotent.exp (s • ad D.L ℚ_[l] Z)) 1 → f (aevalIff_2 α y) = 0) →
    l ^ B ≤ (w + 2) ^ c

structure SubringGenEvalCanData {D₀ : Dt} (U₀ : CoeffConstantZeroCondition D₀.n) (y : MatrixMvPolynomialCondition D₀.n ℝ) (k : snocLast) {l : ℕ} [Fact l.Prime] {p : ℕ} (v : MatrixSubmoduleArithmeticAction p) (E : ℕ) (x : MatrixMvPolynomialCondition D₀.n ℝ)
    (w : ℕ → memPts D₀.n) (𝔱 : CoeffConstantZeroCondition D₀.n) (W : FlipCondition D₀.n ℚ_[l]) : Prop where
  existsMvPolynomialIdeal : SubmoduleForAllDataCondition D₀ U₀ ∧ PlaceValuationIdentityCondition D₀ ∧ D₀.subDep y = U₀ ∧ Minimal (fun V => D₀.valuationPrimes V y ∧ V ≠ ⊥) U₀ ∧ p.Coprime (15 * l)
  pt : (S.C D₀).subalgebraInProof k y ∧ (S.C D₀).subalgebraInProof k x ∧ D₀.IntegralIdentityLogCondition 𝔱 x ∧ D₀.cenImpl 𝔱 = 𝔱
  prodEqZero : ∀ j, w j ∈ D₀.subMembership 3 ∧ expSym (l ^ j) (w j).1 (w (j + 1)).1 ∧ MatrixTranslateIsSymmPhaseCases (S.C D₀) v E ((15 * l ^ j) ^ 3) (arithmeticAction (w (3 * j)) x) y
  lim : Tendsto (fun j => canonicalHeights_3 (isAlgebraicIff (w j).1)) atTop (𝓝 W)
def ElimPushCondition : Prop := ∀ (D₀ : Dt) U₀ y k (l : ℕ) [Fact l.Prime] (ε : FlipCondition D₀.n (intermediateFieldInProof_12 l)), SubmoduleForAllDataCondition D₀ U₀ → PlaceValuationIdentityCondition D₀ → D₀.subDep y = U₀ →
  Minimal (fun V => D₀.valuationPrimes V y ∧ V ≠ ⊥) U₀ → (S.C D₀).subalgebraInProof k y → SubgroupCondition D₀ ε → let lieSub_15 := algebraMapMemV ε (lieSub l (S.C D₀) k y)
  ∃ k' p, ∃ v : MatrixSubmoduleArithmeticAction p, ∃ E x w, ∃ (𝔱 : CoeffConstantZeroCondition D₀.n) (W : FlipCondition D₀.n ℚ_[l]) (minimalInProof_3 : _), ∃ a ∈ lieSub_15 ⊓ algebraMapMemV ε (W.mulVec '' (submoduleMatrixProjectiveVarieties '' (𝔱 : Set _))), SubringGenEvalCanData S U₀ y k' v E x w 𝔱 W ∧
    lieSub l (S.C D₀) k' y = lieSub l (S.C D₀) k y ∧ lieSub_15 ≠ ⊥ ∧ lieSub_15 ≤ minimalInProof_3 ∧ minimalInProof_3 ≤ LinearMap.range ε.mulVecLin ⊓ inlEqMvPolynomial D₀.L lieSub_15 ∧
    Lie.Sub D₀.L minimalInProof_3 ∧ OfFnProdCondition D₀ y ε minimalInProof_3 ∧ ∀ b ∈ minimalInProof_3, (spectrum (intermediateFieldInProof_12 l) (ad D₀.L _ b)).ncard ≤ (spectrum (intermediateFieldInProof_12 l) (ad D₀.L _ a)).ncard
structure IsSymmMatrixCondition {D₀ D : Dt} (ι : submoduleInProof_31 D₀ D) {l : ℕ} [Fact l.Prime] (𝔩 : adjoinFiniteDimensional D₀.n ℚ_[l]) (𝔱 : CoeffConstantZeroCondition D₀.n) (W : FlipCondition D₀.n ℚ_[l])
    (ε : FlipCondition D.n ℚ_[l]) (t : FlipCondition D.n ℚ) (W' : FlipCondition D.n ℚ_[l]) (𝔥 𝔰 : adjoinFiniteDimensional D.n ℚ_[l]) (h Z : MatrixMvPolynomialCondition D.n ℚ_[l]) : Prop where
  toAffinePoint : IsStarProjectionCondition D ∧ (∃ X, PrimeMatrixCondition D₀ D ι 1 X) ∧ valuationSubringInProof D ε ∧ ∀ a, zeroLocusGt a ∈ Submodule.span ℤ {v | ∃ z x, TrdegOverCondition_2 D ⊤ z ∧ v = isAlgebraicIff z *ᵥ ι *ᵥ zeroLocusGt x}
  tor : D.Hom D t ∧ IsOfFinOrder t ∧ ProjectiveVarietiesCondition_3 (l := l) D (canonicalHeights_3 t) ∧ (∀ a ∈ 𝔱, t *ᵥ ι *ᵥ a = ι *ᵥ a) ∧ adjugateMatrix D.L W' ∧ ProjectiveVarietiesCondition_3 D W' ∧ W' * idealSpan_2 ι = idealSpan_2 ι * W
  evalEqFderiv : (∃ ε', valuationSubringInProof D ε' ∧ ε * ε' = 0 ∧ 𝔥 = Submodule.span ℚ_[l] {b | ∃ ω ∈ PureShimura.W.TrdegOverCondition_2 D, ∃ a ∈ 𝔩, b = ε' *ᵥ canonicalHeights_3 ω *ᵥ idealSpan_2 ι *ᵥ a}) ∧
    𝔥.map (W' * canonicalHeights_3 t * W'⁻¹).mulVecLin = 𝔥 ∧ ∃ a, (W' * canonicalHeights_3 t * W'⁻¹) *ᵥ a - a ∉ inlEqMvPolynomial D.L 𝔥
  subringCoefficientNormMap : rangeIdentity_2 D.L h = ⊤ ∧ (∀ a ∈ insert h (𝔰 : Set _), ε *ᵥ a = a ∧ (W' * canonicalHeights_3 t * W'⁻¹) *ᵥ a = a) ∧ Z ∈ 𝔰 ∧ Z ≠ 0 ∧
    IsNilpotent (ad D.L ℚ_[l] Z) ∧ ∀ a ∈ 𝔩, ε *ᵥ idealSpan_2 ι *ᵥ a ∈ wt D.L h 0 ⊓ inlEqMvPolynomial D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i
def TopMinimalCondition : Prop := ∀ (D : Dt) U₀ U y, IsStarProjectionCondition D → Top.SubfieldWittVectorCondition D U₀ → Minimal (fun V => D.valuationPrimes V y ∧ V ≠ ⊥) U₀ → D.subDep y = U₀ →
  D.valuationPrimes U y → U ≠ ⊥ → ∃ F₄ : Subalgebra ℚ (FlipCondition D.n ℚ), ↑F₄ ⊆ W.TrdegOverCondition_2 D ∧
    U = Submodule.span ℚ {b | ∃ ω ∈ F₄, ∃ a ∈ U₀, b = ω *ᵥ a} ∧ ∃ (m : ℕ) (e : Fin m → MatrixMvPolynomialCondition D.n ℚ), (∀ i, e i ∈ U₀) ∧
      (∀ a ∈ U, ∃ ω : Fin m → _, (∀ i, ω i ∈ F₄) ∧ a = ∑ i, ω i *ᵥ e i) ∧
        ∀ ω : Fin m → _, (∀ i, ω i ∈ W.TrdegOverCondition_2 D) → ∑ i, ω i *ᵥ e i = 0 → ω = 0
def DerivationSubringCondition (P : ∀ {D₀ : Dt}, MatrixMvPolynomialCondition D₀.n ℝ → snocLast → ∀ (l : ℕ) [Fact l.Prime], ℕ → MatrixMvPolynomialCondition D₀.n ℝ → (ℕ → memPts D₀.n) → CoeffConstantZeroCondition D₀.n → FlipCondition D₀.n ℚ_[l] → Prop) :
    Prop := ∀ (D₀ : Dt) U₀ y k (l : ℕ) [Fact l.Prime] p (v : MatrixSubmoduleArithmeticAction p) E x w 𝔱 W, SubringGenEvalCanData S (D₀ := D₀) U₀ y k v E x w 𝔱 W → P y k l p x w 𝔱 W
def IsCompactSpanBoundCondition : Prop := DerivationSubringCondition S fun {D₀} y k l _ _ _ _ 𝔱 W => ∀ (ε₀ : FlipCondition D₀.n (intermediateFieldInProof_12 l)) minimalInProof_3 a h₀ lieInProof_140, SubgroupCondition D₀ ε₀ → let lieSub_15 := algebraMapMemV ε₀ (lieSub l (S.C D₀) k y)
  let I := LinearMap.range ε₀.mulVecLin
  a ∈ lieSub_15 ⊓ algebraMapMemV ε₀ (W.mulVec '' (submoduleMatrixProjectiveVarieties '' (𝔱 : Set _))) → lieSub_15 ≠ ⊥ → lieSub_15 ≠ I → lieSub_15 ≤ minimalInProof_3 → lieSub_15 ≤ inlEqMvPolynomial D₀.L lieSub_15 → PlaceSubmoduleCondition D₀.L I minimalInProof_3 a h₀ lieInProof_140 → Pair D₀.L I a lieInProof_140 →
  ∃ D ι ε t W' 𝔥 𝔰 h Z, IsSymmMatrixCondition (D := D) ι (lieSub l (S.C D₀) k y) 𝔱 W ε t W' 𝔥 𝔰 h Z ∧ InjInjectivePadicValNatData D ε ∧
    ∀ M, 3 ≤ M → M.Coprime l → ∀ α ∈ subfieldCanonicalHeights D M ε, GeneralPositionImpl D M ε (aevalIff_2 (α * ι) y)
section
variable {D₀ D : Dt} (ι : submoduleInProof_31 D₀ D) (k : snocLast) (y x : MatrixMvPolynomialCondition D₀.n ℝ) (Γ : Subgroup (memPts D.n)) (N M : ℕ) (A : Finset (submoduleInProof_31 D₀ D))
def LamMatrixCondition : Prop := ∀ u, DualCondition (S.C D) k (aevalIff_2 ι y) u → ∀ γ ∈ Γ, ∃ γ' ∈ Γ, expSym N (u N * γ.1) (γ'.1 * u N)
def EncArrTopEncData : Set (MatrixMvPolynomialCondition D.n ℝ) := {b | ∃ α ∈ A, ∃ γ₀ ∈ D₀.subMembership 3, ∃ u u₀, DualCondition (S.C D₀) k y u ∧ DualCondition (S.C D₀) k x u₀ ∧
  expSym (M ^ 3) (u (M ^ 3) * γ₀.1) (u₀ (M ^ 3)) ∧ b = aevalIff_2 α (arithmeticAction γ₀ x)}
end
def SubmoduleInsertCondition : Prop := ∀ D₀ D (ι : submoduleInProof_31 D₀ D), CastAddCondition D₀ → PlaceValuationIdentityCondition D₀ → ∃ c : ℕ, ∀ (X : ℝ) Γ N M A k x y p (v : MatrixSubmoduleArithmeticAction p) (E d : ℕ),
  LogCardCondition_3 Γ M (insert ι A) D.n X → MatrixZModCondition D Γ N → N ∣ M → (∀ b ∈ ({x, y} : Set _), (S.C D₀).subalgebraInProof k b ∧ (S.C D₀).DerivationMvPolynomialCondition k b X) →
  (S.C D).subalgebraInProof k (aevalIff_2 ι y) → (Module.finrank ℚ k + E + p : ℝ) ≤ X → M.Coprime p → MatrixTranslateIsSymmPhaseCases (S.C D₀) v E (M ^ 3) x y →
  LamMatrixCondition S ι k y Γ N → SubmoduleSubmoduleCondition D Γ (EncArrTopEncData S k y x M A) d → d * X ^ c < Γ.relIndex (D.subMembership 3) →
  ∃ (w : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ), (w : ℝ) ≤ (N + X) ^ c ∧ D.subringInProof_4 3 w f ∧ (∃ b ∈ D.X, f b ≠ 0) ∧ ∀ α ∈ A, f (aevalIff_2 α y) = 0
def LieSubCoprimeCondition : Prop := DerivationSubringCondition S fun {D₀} y k l _ _ x w 𝔱 W => ∀ D ι ε t W' 𝔥 𝔰 h Z M₀,
  IsSymmMatrixCondition (D := D) ι (lieSub l (S.C D₀) k y) 𝔱 W ε t W' 𝔥 𝔰 h Z → M₀ ∣ 15 → 3 ≤ M₀ → M₀.Coprime l → 3 ∣ M₀ * l →
  ∃ k', k ≤ k' ∧ (S.C D).subalgebraInProof k' (aevalIff_2 ι y) ∧ ∀ (c : ℕ) (X₀ : ℝ), ∃ X ≥ X₀, ∃ Γ N j A B d, ∃ α₀ ∈ subfieldCanonicalHeights D M₀ ε,
    LogCardCondition_3 Γ (15 * l ^ j) (insert ι A) D.n X ∧ MatrixZModCondition D Γ N ∧ N ∣ 15 * l ^ j ∧ LamMatrixCondition S ι k' y Γ N ∧
    SubmoduleSubmoduleCondition D Γ (EncArrTopEncData S k' y (arithmeticAction (w (3 * j)) x) (15 * l ^ j) A) d ∧ d * X ^ c < Γ.relIndex (D.subMembership 3) ∧ (N + X + 2) ^ c < (l : ℝ) ^ (B : ℕ) ∧
    ∀ s : ℚ_[l], ∀ α ∈ subfieldInProof_2 D l M₀, ‖s‖ ≤ l ^ B → subringInProof_13 1 (canonicalHeights_3 α * IsNilpotent.exp (s • ad D.L ℚ_[l] Z)) 1 →
      ∃ γ ∈ D.subMembership 3, ∃ β ∈ A, α * α₀ * ι = isAlgebraicIff γ.1 * β
def PrimeIntermediateFieldCondition_3 : Prop := ∀ (D₀ : Dt) U₀ y k (l : ℕ) [Fact l.Prime] (ε : FlipCondition D₀.n (intermediateFieldInProof_12 l)), SubmoduleForAllDataCondition D₀ U₀ → PlaceValuationIdentityCondition D₀ → D₀.subDep y = U₀ →
  Minimal (fun V => D₀.valuationPrimes V y ∧ V ≠ ⊥) U₀ → (S.C D₀).subalgebraInProof k y → SubgroupCondition D₀ ε → let lieSub_15 := algebraMapMemV ε (lieSub l (S.C D₀) k y)
  let I := LinearMap.range ε.mulVecLin
  lieSub_15 = I ∨ ∃ minimalInProof_3 a h lieInProof_140, lieSub_15 ≤ minimalInProof_3 ∧ minimalInProof_3 ≤ inlEqMvPolynomial D₀.L lieSub_15 ∧ a ∈ lieSub_15 ∧ OfFnProdCondition D₀ y ε minimalInProof_3 ∧ PlaceSubmoduleCondition D₀.L I minimalInProof_3 a h lieInProof_140 ∧ ¬ Pair D₀.L I a lieInProof_140
def LatticeSubgroupExtCondition : Prop := InvariantKernel.EtaleCoordinatesCondition S → ElimPushCondition S → LieSubCondition_3 → IsCompactSpanBoundCondition S → SubgroupZModSubsemiringDepCondition → LieSubCoprimeCondition S → SubmoduleInsertCondition S → latticeSubgroup → PrimeIntermediateFieldCondition_3 S
def ExtCondition_6 : Prop := Ext S → AevalIdentitySubmoduleSubmodule → EncArrCondition → PrimeIntermediateFieldCondition_10 → PrimeIntermediateFieldCondition_3 S → SubalgebraPrimeCondition_2 S
end PureShimura.SpecialClosureComplexity
