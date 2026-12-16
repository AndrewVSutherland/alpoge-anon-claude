import P.TranscendenceValuations.TaylorEmbeddings.ArtinLSeries

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set Filter Module
open Fintype (card)
open DynamicalSetting (AlgebraicClosureCarrier)
section uniformMordellCountSharpEqRoot
variable {F K S β σ κ ι : Type} [Field F] [Field K] [Field S] [Algebra F K] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
structure HasDerivAtCondition (x : ι → K) (a X : K) {l : ℕ} (e : Fin l → K) (h : κ → K) (δ : Fin l → ℤ) : Prop where
  ne : X ≠ 0 ∧ ∀ j, e j ≠ 0
  mem : X ∈ range x ∧ ∀ j, X * e j ∈ range x
  mon : a = ∏ j, e j ^ δ j ∧ ∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j
def logLeNatAbs (D : κ → Derivation F K K) {l : ℕ} (e : Fin l → K) (h : κ → K) : K := (∏ j, e j) * evalInProof D h / ∏ i, h i
structure Ab [Algebra F S] [Algebra AlgebraicClosureCarrier S] (s : β → S) (Δ : β ⊕ σ → Derivation AlgebraicClosureCarrier S S) (x : ι → S) (Ψ : ℕ → ℕ → Submodule F S) : Prop where
  one : 1 ∈ Ψ 0 0 ∧ ∀ i, x i ∈ Ψ 0 1
  mul : ∀ w c w' c', Ψ w c * Ψ w' c' ≤ Ψ (w + w') (c + c')
  wr : ∀ w c f, (∀ o, f o ∈ Ψ w c) → pderivDivisibility (Δ <| .inr ·) f ∈ Ψ ((card σ + 1) * w + 1) ((card σ + 1) * c)
  ext : ∀ (v : β ⊕ σ → S) (P : MvPolynomial (β ⊕ σ) AlgebraicClosureCarrier) g n r w c, evalInProof Δ v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, (g * ∏ i, v i) ^ n ∈ Ψ (n * w) (n * c) →
    (g * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * evalInProof Δ v ∈ Ψ (r * w + 1) (r * c) → g * evalInProof Δ v ∈ Ψ (w + 1) c
def finrankBound {L : Type} [Field L] {O : ValuationSubring L} (φ : O →+* S) (G : Set L) : Set S := φ '' {g | g.1 ∈ G}
end uniformMordellCountSharpEqRoot
def ValuationSubringIsTranscendenc (p : ∀ (Ω L S β σ : Type) [Field Ω] [Field L] [Field S] [Algebra Ω L] [Algebra AlgebraicClosureCarrier S] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] (O : ValuationSubring L),
    (O →+* S) → (σ → Derivation Ω L L) → (β → S) → (β ⊕ σ → Derivation AlgebraicClosureCarrier S S) → Prop) : Prop :=
  ∀ (Ω L S β σ : Type) [Field Ω] [Field L] [Field S] [Algebra AlgebraicClosureCarrier Ω] [Algebra Ω L] [Algebra AlgebraicClosureCarrier L] [IsScalarTower AlgebraicClosureCarrier Ω L] [Algebra AlgebraicClosureCarrier S] [Fintype β] [DecidableEq β] [Fintype σ]
    [DecidableEq σ] (O : ValuationSubring L) (φ : O →+* S) (t : Option β → Ω) (y : σ → L) D s y' Δ, IntermediateFieldCharZeroCondition AlgebraicClosureCarrier L → IsTranscendenceBasis AlgebraicClosureCarrier t → subringInProof_4 (k := Ω) y D →
    IsTranscendenceBasisValuation AlgebraicClosureCarrier O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl none) → IooCarrierCondition O (algebraMap Ω L (t none)) → Function.Surjective φ → IsLocalHom φ →
    (∀ c : AlgebraicClosureCarrier, ∃ h, φ ⟨algebraMap AlgebraicClosureCarrier L c, h⟩ = algebraMap AlgebraicClosureCarrier S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t (some j)), h⟩ = s j) → (∀ j, ∃ h, φ ⟨y j, h⟩ = y' j) →
    subringInProof_4 (k := AlgebraicClosureCarrier) (Sum.elim s y') Δ → p Ω L S β σ O φ D s Δ
def RangeAlgebraMapCondition : Prop := ValuationSubringIsTranscendenc fun Ω L S _ _ _ _ _ _ _ _ _ _ _ O φ D s Δ => ∀ (F ι : Type) [Field F] [Algebra F S] [Fintype ι] (x : ι → O), range (algebraMap F S) ⊆ finrankBound φ (range (algebraMap Ω L)) →
  ∃ Ψ : ℕ → ℕ → Submodule F S, Ab s Δ (φ ∘ x) Ψ ∧ ∀ w c, (Ψ w c : Set S) = finrankBound φ {g | TwoFamGenSymData D w (fun O' => ht (fun i => (x i : L)) O' ^ c) g}
def UniformBoundsGeneralPosition_2 (p : ∀ (F K S β σ κ : Type) [Field F] [Field K] [Field S] [Algebra F K] [Algebra K S] [Algebra F S] [Algebra AlgebraicClosureCarrier S] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    [Fintype κ] [DecidableEq κ], (β → S) → (σ → S) → (κ → K) → (κ → Derivation F K K) → (β ⊕ σ ⊕ κ → Derivation AlgebraicClosureCarrier S S) → Prop) : Prop :=
  ∀ (F K S β σ κ : Type) [Field F] [Field K] [Field S] [Algebra AlgebraicClosureCarrier F] [Algebra F K] [Algebra K S] [Algebra F S] [Algebra AlgebraicClosureCarrier S] [IsScalarTower F K S] [IsScalarTower AlgebraicClosureCarrier F S]
    [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] (s : β → F) ξ y D Δ, IsTranscendenceBasis AlgebraicClosureCarrier s → subringInProof_4 (k := F) y D →
    subringInProof_4 (k := AlgebraicClosureCarrier) (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ → p F K S β σ κ (algebraMap F S ∘ s) ξ y D Δ
def EvalSubmoduleCondition {F S σ : Type} [Field F] [Field S] [Algebra F S] [Fintype σ] (U : Submodule F S) (a : S) (ξ : σ → S) (N : ℕ) : Prop := a ≠ 0 ∧ ∀ γ : σ → ℕ, (∀ i, γ i ≤ N) → a * ∏ i, ξ i ^ γ i ∈ U
def SubmoduleLamCondition_5 : Prop := UniformBoundsGeneralPosition_2 fun F K S _ σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ => ∀ M (x : Fin M → K) (Ψ : ℕ → ℕ → Submodule F S) a X l e (h : κ → K) δ lam W (ρ : K) w c c₀, Ab s Δ (algebraMap K S ∘ x) Ψ →
  insert 1 (range y) ⊆ range x → adjoin F (range x) = ⊤ → HasDerivAtCondition (l := l) x a X e h δ → evalInProof D h ≠ 0 → 0 < W → EvalSubmoduleCondition (Ψ (lam * W) 0) (algebraMap K S a) ξ (2 * W + 1) →
  (∀ v ∈ aevalIdentity_2 F x ^ (c + l + 1), algebraMap K S (ρ * v) ∈ Ψ w c₀) → ∀ γ : σ → ℕ, (∀ i, γ i ≤ 1) → ∀ v ∈ aevalIdentity_2 F x ^ c,
    algebraMap K S (ρ * (∏ j, e j ^ (δ j / W)) * logLeNatAbs D e h * X ^ (l + 1) * v) * ∏ i, ξ i ^ γ i ∈ Ψ (w + lam + 1) c₀
def ValuationSubringOverCondition_4 : Prop := FrameElimCondition_2 fun F K κ _ _ _ _ _ _ D => ∀ O : ValuationSubring K, Over F O → ∀ a ≠ (0 : K), ∀ u : κ → K, (∀ i, u i ∈ O) →
  ∃ (l : ℕ) (e : Fin l → K) (h : κ → K) (δ : Fin l → ℤ), HasDerivAtCondition (Option.elim · 1 e) a 1 e h δ ∧ (∀ j, e j ∈ O) ∧ evalInProof D h ≠ 0 ∧ evalInProof D u / logLeNatAbs D e h ∈ O
def InsertRangeCondition {F K κ : Type} [Field F] [Field K] [Algebra F K] [Fintype κ] [DecidableEq κ] (y : κ → K) (D : κ → Derivation F K K) {M n : ℕ} (x : Fin M → K) (a : K) (m : ℕ) (g : Fin n → K) : Prop :=
  insert 1 (range y) ⊆ range x ∧ adjoin F (range x) = ⊤ ∧ ∃ (b l : ℕ) (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → κ → K) (δ : Fin b → Fin l → ℤ), (∀ i, HasDerivAtCondition x a (X i) (e i) (h i) (δ i) ∧
    evalInProof D (h i) ≠ 0 ∧ ∀ j, X i * g j / logLeNatAbs D (e i) (h i) ^ m ∈ range x) ∧ ∀ c, ∃ N, aevalIdentity_2 F x ^ (c + N) ≤ aevalIdentity_2 F (X ^ c) * aevalIdentity_2 F x ^ N
def SubmoduleLamCondition_4 : Prop := FrameElimCondition_2 fun _ K _ _ _ _ _ _ y D => ∀ m > 0, ∀ a ≠ (0 : K), ∀ n (g : Fin n → K), (∀ j, g j ∈ ratFuncSubmodule D m) → ∃ (M : ℕ) (x : Fin M → K), InsertRangeCondition y D x a m g
def SubmoduleLamCondition_6 : Prop := UniformBoundsGeneralPosition_2 fun F K S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ => ∀ M (x : Fin M → K) (Ψ : ℕ → ℕ → Submodule F S) a m n (g : Fin n → K) lam W, Ab s Δ (algebraMap K S ∘ x) Ψ →
  InsertRangeCondition y D x a m g → 0 < W → EvalSubmoduleCondition (Ψ (lam * W) 0) (algebraMap K S a) ξ (2 * W + 1) → ∃ c, ∀ J, ∀ f ∈ aevalIdentity_2 F g ^ (W * J), algebraMap K S (a ^ (m * J) * f) ∈ Ψ ((lam + 1) * m * W * J) c
def BoxCondition_2 (p : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Algebra AlgebraicClosureCarrier k] [Algebra AlgebraicClosureCarrier F], Prop) : Prop :=
  BGtPrimePrimeSetoidData fun k F K _ _ _ _ _ _ => ∀ [Algebra AlgebraicClosureCarrier k] [Algebra AlgebraicClosureCarrier F] [IsScalarTower AlgebraicClosureCarrier k F], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → IntermediateFieldCharZeroCondition k K → NumberFieldHeightOneSpectrum k K → p k F K
def BoxConditionBoxCondition : Prop := BoxCondition_2 fun k F K _ _ _ _ _ _ _ _ => ∀ (U : Set K) N, Box k F U N → ∀ (β κ : Type) [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] (s : β → F) (y : κ → K),
  IsTranscendenceBasis AlgebraicClosureCarrier s → IsTranscendenceBasis F y → ∃ (Ω L S σ : Type) (_ : Field Ω) (_ : Field L) (_ : Field S) (_ : Fintype σ) (_ : DecidableEq σ) (_ : Algebra AlgebraicClosureCarrier Ω) (_ : Algebra k Ω)
    (_ : Algebra Ω L) (_ : Algebra AlgebraicClosureCarrier L) (_ : Algebra k L) (_ : IsScalarTower AlgebraicClosureCarrier Ω L) (_ : IsScalarTower k Ω L) (_ : Algebra K S) (_ : Algebra F S) (_ : Algebra AlgebraicClosureCarrier S) (_ : IsScalarTower F K S)
    (_ : IsScalarTower AlgebraicClosureCarrier F S) (O : ValuationSubring L) (φ : O →+* S) (t : Option β → Ω) (z : σ → F) (ξ : σ → L) (finiteIndexInProof : σ → S) (j : K →ₐ[k] L) (a : K),
    LeadInlCarrier Ω j ∧ IsTranscendenceBasis k z ∧ (∀ i, ∃ c ≠ (0 : Ω), ∃ c' : Ω, ξ i = c • j (algebraMap F K (z i)) + algebraMap Ω L c') ∧ IntermediateFieldCharZeroCondition AlgebraicClosureCarrier L ∧ IsTranscendenceBasis AlgebraicClosureCarrier t ∧
    IsTranscendenceBasisValuation AlgebraicClosureCarrier O (Sum.elim (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ y))) (.inl none) ∧ IooCarrierCondition O (algebraMap Ω L (t none)) ∧ Function.Surjective φ ∧ IsLocalHom φ ∧
    (∀ c : AlgebraicClosureCarrier, ∃ h, φ ⟨algebraMap AlgebraicClosureCarrier L c, h⟩ = algebraMap AlgebraicClosureCarrier S c) ∧ (∀ i, ∃ h, φ ⟨algebraMap Ω L (t (some i)), h⟩ = algebraMap F S (s i)) ∧ (∀ i, ∃ h, φ ⟨ξ i, h⟩ = finiteIndexInProof i) ∧
    (∀ f, ∃ h, φ ⟨j f, h⟩ = algebraMap K S f) ∧ range (algebraMap F S) = finrankBound φ (range (algebraMap Ω L)) ∧ AlgebraicIndependent K finiteIndexInProof ∧
    (∀ V : Set K, finrankBound φ (span Ω (j '' V)) ⊆ span (adjoin F (range finiteIndexInProof)) (algebraMap K S '' V)) ∧
    a ≠ 0 ∧ ∀ γ : σ → ℕ, (∀ i, γ i ≤ N) → algebraMap K S a * ∏ i, finiteIndexInProof i ^ γ i ∈ finrankBound φ (span Ω (j '' U))
def BoxConditionLamCondition : Prop := BoxCondition_2 fun k F K _ _ _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D lam W, subringInProof_4 (k := k) z D → 0 < W → Box k F (ratFuncSubmodule D (lam * W) : Set K) (2 * W + 1) →
  (Function.Surjective (algebraMap F K) → subringInProof k K (lam + 1)) ∧ (GeneralType k K → ∀ m > 0, ∀ d : ℕ, subringInProof F K m → Algebra.trdeg F K = d →
    ∃ w, ∀ J, (W * J + d).choose d ≤ finrankLeMinpoly F (ratFuncSubmodule D ((lam + 1) * m * W * J + w) : Set K))
def SpanAdjoinCondition_2 : Prop := MatrixIsHomogeneousCondition → UpdateSubringCondition → GeneralTypeIsAlgebraicCondition → NumberFieldFinrankCondition_2 → IntermediateFieldInrInlCondition → SubringSpanCondition → SubringIsAlgebraicCondition → RangeAlgebraMapCondition → SubmoduleLamCondition_5 → SubmoduleLamCondition_4 → SubmoduleLamCondition_6 → BoxConditionBoxCondition → BoxConditionLamCondition
def SpanAdjoinCondition : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ z D => ∀ [Algebra AlgebraicClosureCarrier k], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → ∀ m, ∀ g ≠ 0, TwoFamGenSymData D m (fun O => (ht z O)⁻¹) g →
  span (adjoin k (range z)) (ratFuncSubmodule D ((card σ + 1) * m + 1) : Set K) = ⊤
def EtaleCoordinatesIsOpenCondition : Prop := ∀ n e : ℕ, ∃ m > 0, CharZeroCondition_5 fun k K _ _ _ => ∀ z : Fin (n + 1) → K, adjoin k (range z) = ⊤ → Algebra.trdeg k K = n → NumberFieldHeightOneSpectrum k K →
  (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ e ∧ MvPolynomial.aeval z P = 0) → GeneralType k K → subringInProof k K m
def TrdegGeneralTypeCondition_4 : Prop := ∀ n : ℕ, ∃ m > 0, CharZeroCondition_5 fun k K _ _ _ => ∀ [Algebra AlgebraicClosureCarrier k], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → NumberFieldHeightOneSpectrum k K → Algebra.trdeg k K = n → GeneralType k K → subringInProof k K m
def GeneralPositionBoundedDegree_4 : Prop := MatrixIsHomogeneousCondition → GeneralTypeIsAlgebraicCondition → TrdegSubmoduleCondition_4 → IntermediateFieldInrInlCondition → SubringIsAlgebraicCondition → BoxConditionLamCondition → SpanAdjoinCondition → EtaleCoordinatesIsOpenCondition → TrdegGeneralTypeCondition_4
def GeneralPositionBoundedDegree_3 : Prop := MatrixIsHomogeneousCondition → GeneralTypeIsAlgebraicCondition → SubringContainsSpecialLinear_2 → MatrixLogAddSubgroupCondition → IntermediateFieldInrInlCondition → SubringSpanCondition → SubringIsAlgebraicCondition → BoxConditionLamCondition → SpanAdjoinCondition → TrdegGeneralTypeCondition_4 → GeneralPosition.BoundedDegreeImpl
def BinaryPolynomialIsAlgClosedCondition : Prop := IsAlgClosedCharZeroCondition_5 fun k _ => ∀ N δ, ∃ B, ∀ X : Set (Fin N → k), GeneralPosition.CutOutInWeight δ X → ∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, MvPolynomial.aeval ξ P = 0 ↔ ∀ x ∈ X, MvPolynomial.eval x P = 0) → ∀ n (y : Fin n → L), (∀ i, y i ∈ aevalIdentity_2 k ξ) → ¬ AlgebraicIndependent k y →
    ∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ B ∧ MvPolynomial.aeval y P = 0
def RangeAdjoinCondition_3 : Prop := ∀ N B m : ℕ, ∃ c, FrameElimCondition_2 fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ aevalIdentity_2 k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ B ∧ MvPolynomial.aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, TwoFamGenSymData D m (fun O => ht ξ O ^ (2 * N * m)) g → d * g ∈ span k (insert 1 (range ξ)) ^ c
def IsAlgClosedMvPolynomialCondition : Prop := IsAlgClosedCharZeroCondition_5 fun k _ => ∀ N δ, ∃ B, ∀ X : Set (Fin N → k), GeneralPosition.CutOutInWeight δ X → ∀ e, GeneralPosition.Dominates e X → GeneralPosition.Dominates B X
def GeneralPositionBoundedDegree : Prop := MatrixIsHomogeneousCondition → SubringIsAlgebraicCondition → BinaryPolynomialIsAlgClosedCondition → RangeAdjoinCondition_3 → GeneralPosition.BoundedDegreeImpl → IsAlgClosedMvPolynomialCondition
def GeneralPositionLangCondition : Prop := IsAlgClosedMvPolynomialCondition → GeneralPosition.UniformlyEncardCondition → GeneralPosition.LangImpl
theorem aevalInProof_4 (vEqZero : MatrixIsHomogeneousCondition) (uniformBounds : UpdateSubringCondition) (sub : GeneralTypeIsAlgebraicCondition) (factorialBound : NumberFieldFinrankCondition_2) (totalDegreeIffEval : SubringContainsSpecialLinear_2) (evalEqSum : MatrixLogAddSubgroupCondition) (aevalIdentity_6 : AlgebrCondition) (ptsLeDetIdentity : SubmoduleTrdegCondition) (uniformBoundsArtinLSeries : ArtinLSeriesImpl) (ord : BasisIntermediateFieldCondition) (completionIdentity : OrderIntermediateFieldCondition) (isAlgebraicIff_2 : MatrixZModCondition_3) (valuationEqOne_22 : MvPowerSeriesOrderCondition) (box : AlgebrConditionArtinLSeriesCondition)
    (elimEqMonomial : IntermediateFieldInrInlCondition) (uniformBounds_7 : SubringSpanCondition) (uniformBounds_3 : SubringIsAlgebraicCondition) (psi : RangeAlgebraMapCondition) (uniformBounds_38 : SubmoduleLamCondition_5) (uniformBounds_51 : SubmoduleLamCondition_4) (uniformBounds_55 : SubmoduleLamCondition_6) (uniformBounds_42 : BoxConditionBoxCondition) (tow : SpanAdjoinCondition_2) (aevalDistinct_2 : SpanAdjoinCondition) (maxIdentity : EtaleCoordinatesIsOpenCondition) (hm0 : GeneralPositionBoundedDegree_4) (hmkImpl : GeneralPositionBoundedDegree_3) (deg : BinaryPolynomialIsAlgClosedCondition)
    (uniformBounds_59 : RangeAdjoinCondition_3) (logHeightBound : GeneralPositionBoundedDegree) (uniformPoints_40 : GeneralPositionLangCondition) : GeneralPosition.BoundedDegreeImpl ∧ (GeneralPosition.UniformlyEncardCondition → GeneralPosition.LangImpl) :=
  have t := tow vEqZero uniformBounds sub factorialBound elimEqMonomial uniformBounds_7 uniformBounds_3 psi uniformBounds_38 uniformBounds_51 uniformBounds_55 uniformBounds_42
  have b := hmkImpl vEqZero sub totalDegreeIffEval evalEqSum elimEqMonomial uniformBounds_7 uniformBounds_3 t aevalDistinct_2 (hm0 vEqZero sub (box vEqZero aevalIdentity_6 ptsLeDetIdentity uniformBoundsArtinLSeries ord completionIdentity isAlgebraicIff_2 valuationEqOne_22) elimEqMonomial uniformBounds_3 t aevalDistinct_2 maxIdentity)
  ⟨b, uniformPoints_40 (logHeightBound vEqZero uniformBounds_3 deg uniformBounds_59 b)⟩
end UniformBounds
