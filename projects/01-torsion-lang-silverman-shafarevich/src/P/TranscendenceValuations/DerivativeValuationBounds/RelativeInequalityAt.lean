import P.TranscendenceValuations.TrdegIntermediateFields.Quantitative
import P.TranscendenceValuations.MordellLangCurves.GeneralPosition
import P.TranscendenceValuations.SeparableDerivations.LeOneIffLeOneIsSeparable

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set
section uniformMordellCountSharpEqRoot
variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ]
structure subringInProof_4 (z : σ → K) (D : σ → Derivation k K K) : Prop where
  fg : (⊤ : IntermediateField k K).FG
  tb : IsTranscendenceBasis k z
  dual : ∀ a b, D a (z b) = if a = b then 1 else 0
def BoundedByJacobianPower (D : σ → Derivation k K K) (O : ValuationSubring K) (m : ℕ) (g : K) (γ : O.ValueGroup) : Prop :=
  ∃ u : σ → K, (∀ i, u i ∈ O) ∧ O.valuation g ≤ γ * O.valuation (evalInProof D u) ^ m
variable (k) in
def KillKillData (O : ValuationSubring K) : Prop := IsDiscreteValuationRing O ∧ Over k O
def TwoFamGenSymData (D : σ → Derivation k K K) (m : ℕ) (w : ∀ O : ValuationSubring K, O.ValueGroup) (g : K) : Prop := ∀ O, KillKillData k O → BoundedByJacobianPower D O m g (w O)
def ht [Fintype ι] (b : ι → K) (O : ValuationSubring K) : O.ValueGroup := max 1 (valueGroupInProof O b)
variable (k) in
def IsTranscendenceBasisValuation (O : ValuationSubring K) (u : σ → K) (i : σ) : Prop := IsTranscendenceBasis k u ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (MvPolynomial.aeval u P) = 1
def IooCarrierCondition (O : ValuationSubring K) (π : K) : Prop := π ≠ 0 ∧ O.valuation π < 1 ∧ ∀ a, O.valuation a < 1 → O.valuation a ≤ O.valuation π
def DifferentiableOnIccCondition (δ : K → K) (O : ValuationSubring K) (S : Set K) : Prop := ∀ a ∈ S, a ∈ O → δ a ∈ O
def Et (O : ValuationSubring K) (θ : K) (χ : Polynomial k) : Prop := χ.Monic ∧ Polynomial.aeval θ χ = 0 ∧
  (∀ n, algebraMap k K (χ.coeff n) ∈ O) ∧ O.valuation (Polynomial.aeval θ χ.derivative) = 1
variable (k K) in
def MvPolynomialAevalCondition : Prop := ∀ S : Finset K, Nonempty (Algebra.adjoin k (S : Set K) →ₐ[k] k)
def LeadInlCarrier (F : Type) {L : Type} [Field F] [Field L] [Algebra F L] [Algebra k L] (j : K →ₐ[k] L) : Prop :=
  adjoin F (range j) = ⊤ ∧ Algebra.trdeg F L = Algebra.trdeg k K
end uniformMordellCountSharpEqRoot
abbrev IntermediateFieldCharZeroCondition (k K : Type) [Field k] [Field K] [Algebra k K] : Prop := (⊤ : IntermediateField k K).FG
def CharZeroCondition_5 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], p k K
def DerivationSubringCondition (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], Prop) : Prop :=
  CharZeroCondition_5 fun k K _ _ _ => IntermediateFieldCharZeroCondition k K → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], p k K σ
def FrameElimCondition_2 (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → K) → (σ → Derivation k K K) → Prop) : Prop :=
  DerivationSubringCondition fun k K σ _ _ _ _ _ => ∀ z D, subringInProof_4 z D → p k K σ z D
def UniformBoundsCondition_2 (p : ∀ (k F L K : Type) [Field k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [Algebra k K], (K →ₐ[k] L) → Prop) : Prop :=
  BGtPrimePrimeSetoidData fun k F L _ _ _ _ _ _ => ∀ (K : Type) [Field K] [Algebra k K] j, p k F L K j

def MatrixIsHomogeneousCondition : Prop := DerivationSubringCondition fun k K σ _ _ _ _ _ => ∀ z : σ → K, IsTranscendenceBasis k z → (∃! D, subringInProof_4 (k := k) z D) ∧
  ∀ z' D, subringInProof_4 (k := k) z' D → evalInProof D z ≠ 0 ∧ ∀ D', subringInProof_4 (k := k) z D' → ∀ u, evalInProof D u = evalInProof D z * evalInProof D' u
def UpdateSubringCondition : Prop := DerivationSubringCondition fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i, IsTranscendenceBasisValuation k O u i → KillKillData k O ∧ (∀ j, u j ∈ O) ∧ (∃ π, IooCarrierCondition O π) ∧ (∀ π, IooCarrierCondition O π → IsTranscendenceBasisValuation k O (Function.update u i π) i) ∧
  (∀ D, subringInProof_4 (k := k) u D → ∀ z : σ → K, O.valuation (evalInProof D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (evalInProof D z * u i) < 1)) ∧
  ∀ (S : Type) [Field S] [Algebra k S] (φ : O →+* S) (w : {j // j ≠ i} → S), Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k K c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) → IntermediateFieldCharZeroCondition k S ∧ IsTranscendenceBasis k w
def RelativeInequalityAtValuation : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ _ D => ∀ O, KillKillData k O → (∀ a, BoundedByJacobianPower D O 1 a 1) ∨ ∃ (u : σ → K) (i : σ), IsTranscendenceBasisValuation k O u i ∧ IooCarrierCondition O (u i)
def ValuationSubringPolynomialCondition : Prop := CharZeroCondition_5 fun k K _ _ _ => ∀ (O : ValuationSubring K) θ (χ : Polynomial k) (δ : Derivation ℤ K K), Et O θ χ →
  DifferentiableOnIccCondition δ O (range (algebraMap k K)) → DifferentiableOnIccCondition δ O (adjoin k {θ})
def IsIntegralComapCondition : Prop := DerivationSubringCondition fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i, IsTranscendenceBasisValuation k O u i → (∃ h, IsIntegral (O.comap (algebraMap (adjoin k (range u)) K)) h ∧ O.valuation h = 1 ∧
    ∀ O', IsTranscendenceBasisValuation k O' u i → O' = O ∨ O'.valuation h < 1) ∧
  (IooCarrierCondition O (u i) → ∃ (θ : K) (χ : Polynomial (adjoin k (range u))), adjoin (adjoin k (range u)) {θ} = ⊤ ∧ Et O θ χ)
def SubmoduleAnalyticOnNhdCondition : Prop := DerivationSubringCondition fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i (δ : Derivation ℤ K K), IsTranscendenceBasisValuation k O u i → IooCarrierCondition O (u i) →
  DifferentiableOnIccCondition δ O (range (algebraMap k K) ∪ range u) → DifferentiableOnIccCondition δ O univ
def RelativeInequalityAtCardCondition : Prop := FrameElimCondition_2 fun k K σ _ _ _ _ _ z D => ∀ O, KillKillData k O → BoundedByJacobianPower D O 1 1 (ht z O ^ (2 * Fintype.card σ)) ∧
  (∀ (u : σ → K) i m g γ, IsTranscendenceBasisValuation k O u i → IooCarrierCondition O (u i) → (BoundedByJacobianPower D O m g γ ↔ O.valuation g ≤ γ * O.valuation (evalInProof D u) ^ m)) ∧
  ∀ m g γ, BoundedByJacobianPower D O m g γ → (∀ g', BoundedByJacobianPower D O m g' γ → BoundedByJacobianPower D O m (g + g') γ) ∧ (∀ m' g' γ', BoundedByJacobianPower D O m' g' γ' → BoundedByJacobianPower D O (m + m') (g * g') (γ * γ')) ∧
    ∀ a γ', O.valuation a * γ ≤ γ' → BoundedByJacobianPower D O m (a * g) γ'
def IdealValuationSubringCondition_3 : Prop := UniformBoundsCondition_2 fun k F L K _ _ _ _ _ _ _ _ j => ∀ (σ τ : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (z : σ → K) D (y : τ → L) D',
  subringInProof_4 (k := k) z D → subringInProof_4 (k := F) y D' → Algebra.IsAlgebraic (adjoin F (range j)) L →
    ∃ φ ≠ 0, ∀ O, KillKillData F O → ∀ u, (∀ i, j (u i) ∈ O) → BoundedByJacobianPower D' O 1 (φ * j (evalInProof D u)) 1
def MvPolynomialCardCondition : Prop := BGtPrimePrimeSetoidData fun k F L _ _ _ _ _ _ => ∀ (σ τ : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (z : σ → L) D D' (e : τ ↪ σ),
  subringInProof_4 (k := k) z D → subringInProof_4 (k := F) (z ∘ e) D' → (∀ i ∉ range e, z i ∈ range (algebraMap F L)) →
    (∀ i a, D (e i) a = D' i a) ∧ ∀ O, KillKillData F O → ∀ m g γ, BoundedByJacobianPower D O m g γ ↔ BoundedByJacobianPower D' O m g γ
def SubringSubCondition : Prop := CharZeroCondition_5 fun k K _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → K) (x : κ → K), (∀ i, IsAlgebraic (adjoin k (range z)) (x i)) →
  ∃ d ≠ 0, ∃ l, ∀ O : ValuationSubring K, Over k O → O.valuation d * ht x O ≤ ht z O ^ l
def NumberFieldFinrankCondition_2 : Prop := FrameElimCondition_2 fun k K _ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (x : ι → K), (GeneralType k K → ∃ m > 0, ∃ g ≠ 0, TwoFamGenSymData D m (fun O => (ht x O)⁻¹) g) ∧
  (Algebra.IsAlgebraic (adjoin k (range x)) K → ∀ m > 0, ∀ g ≠ 0, TwoFamGenSymData D m (fun O => (ht x O)⁻¹) g → GeneralType k K)
def GeneralTypeIsAlgebraicCondition : Prop := UniformBoundsCondition_2 fun k F L K _ _ _ _ _ _ _ _ j => GeneralType k K → IntermediateFieldCharZeroCondition F L → Algebra.IsAlgebraic (adjoin F (range j)) L → GeneralType F L
def PtsTailGtCondition : Prop := CharZeroCondition_5 fun K L _ _ _ => Algebra.IsAlgebraic K L → ∀ g ≠ (0 : L), ∃ e > 0, ∃ N ≠ (0 : K), ∀ (valuationSubringRatFunc_4 : ValuationSubring K) (a : K),
  (∀ O : ValuationSubring L, O.comap (algebraMap K L) = valuationSubringRatFunc_4 → O.valuation g ≤ O.valuation (algebraMap K L a)) → valuationSubringRatFunc_4.valuation N ≤ valuationSubringRatFunc_4.valuation a ^ e
def IntermediateFieldIsAlgClosed : Prop := BGtPrimePrimeSetoidData fun k K L _ _ _ _ _ _ => ∀ (σ ι κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] (z : σ → L) D (x : κ → K) M (w : Fin M → ι → K) g,
  subringInProof_4 (k := k) z D → Algebra.IsAlgebraic (adjoin k (range x)) K → Algebra.IsAlgebraic K L → 0 < M → g ≠ 0 →
  (∀ l, ∃ (θ : L) (χ : Polynomial K), adjoin K {θ} = ⊤ ∧ ∀ O, Over k O → (∀ i, algebraMap K L (w l i) ∈ O) → Et O θ χ) →
  TwoFamGenSymData D M (fun O => (ht (algebraMap K L ∘ x) O * ∏ l, ht (algebraMap K L ∘ w l) O)⁻¹) g → GeneralType k K
def AlgebraicIndependentAdjoinCondition_3 : Prop := UniformBoundsCondition_2 fun k F L K _ _ _ _ _ _ _ _ j => ∀ n (s : Fin n → F), AlgebraicIndependent k s → adjoin k (range s) = ⊤ → IntermediateFieldCharZeroCondition k K → LeadInlCarrier F j →
  GeneralType F L → GeneralType k K
def SubringContainsSpecialLinear_2 : Prop := UniformBoundsCondition_2 fun k F L K _ _ _ _ _ _ _ _ j => IntermediateFieldCharZeroCondition k K → LeadInlCarrier F j → GeneralType F L → GeneralType k K
def MvPolynomialAnalyticOnNhdCondition : Prop := CharZeroCondition_5 fun K L _ _ _ => ∀ t : L, Transcendental K t → adjoin K {t} = ⊤ → ¬ GeneralType K L
def NumberFieldSubringCondition_3 : Prop := CharZeroCondition_5 fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (s : ι → K) (u : K) (m : ℕ), Transcendental k u → ∃ W ≤ span k (range s),
  (∀ f ∈ W, ∀ O : ValuationSubring K, Over k O → O.valuation (u ^ m * f) ≤ valueGroupInProof O s) ∧
  Module.finrank k (span k (range s)) ≤ Module.finrank k W + m * Module.finrank k⟮u⟯ (span k⟮u⟯ (range s))
def MatrixLogAddSubgroupCondition : Prop := (UniformBoundsCondition_2 fun k F L K _ _ _ _ _ _ _ _ j => IntermediateFieldCharZeroCondition k K → NumberFieldHeightOneSpectrum k K → LeadInlCarrier F j → NumberFieldHeightOneSpectrum F L ∧
    (∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ)) ∧
    ∀ (F' L' : Type) [Field F'] [Field L'] [Algebra k F'] [Algebra F' L'] [Algebra k L'] [IsScalarTower k F' L'] (j' : K →ₐ[k] L') (s : F →ₐ[k] F'),
      LeadInlCarrier F' j' → ∃ α : L →ₐ[k] L', (∀ a, α (j a) = j' a) ∧ ∀ c, α (algebraMap F L c) = algebraMap F' L' (s c)) ∧
  CharZeroCondition_5 fun k K _ _ _ => IntermediateFieldCharZeroCondition k K → ∀ (F : Type) [Field F] [Algebra k F], ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra k L) (_ : IsScalarTower k F L)
    (j : K →ₐ[k] L), LeadInlCarrier F j
def UniformBoundsCondition (p : ∀ (Ω R L I : Type) [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] [DecidableEq I], (I → R →ₐ[Ω] L) → Prop) : Prop :=
  CharZeroCondition_5 fun Ω R _ _ _ => IntermediateFieldCharZeroCondition Ω R → NumberFieldHeightOneSpectrum Ω R → ∀ (L I : Type) [Field L] [Algebra Ω L] [Fintype I] [DecidableEq I] ι, PadicAlgClCondition ι → p Ω R L I ι
def NumberFieldSubfieldCondition : Prop := (CharZeroCondition_5 fun Ω R _ _ _ => IntermediateFieldCharZeroCondition Ω R → ∀ (I : Type) [Fintype I], ∃ (L : Type) (_ : Field L) (_ : Algebra Ω L) (ι : I → R →ₐ[Ω] L), PadicAlgClCondition ι) ∧
  UniformBoundsCondition fun Ω R L I _ _ _ _ _ _ _ ι => IntermediateFieldCharZeroCondition Ω L ∧ NumberFieldHeightOneSpectrum Ω L ∧ (MvPolynomialAevalCondition Ω R → MvPolynomialAevalCondition Ω L) ∧
    (∀ (κ : Type) (y : κ → R), IsTranscendenceBasis Ω y → IsTranscendenceBasis Ω fun p : I × κ => ι p.1 (y p.2)) ∧
    (∀ (κ : Type) (ψ : κ → R), LinearIndependent Ω ψ → LinearIndependent Ω fun J : I → κ => ∏ i, ι i (ψ (J i))) ∧
    (∀ i, LeadInlCarrier (⨆ j : {j // j ≠ i}, (ι j.1).fieldRange :) (ι i)) ∧
    ∀ (L' I' : Type) [Field L'] [Algebra Ω L'] [Fintype I'] (ι' : I' → R →ₐ[Ω] L') (e : I ↪ I'), PadicAlgClCondition ι' → ∃ α : L →ₐ[Ω] L', ∀ i a, α (ι i a) = ι' (e i) a
def MatrixDerivationCondition_2 : Prop := CharZeroCondition_5 fun F K _ _ _ => ∀ r (ψ : Fin r → K) (B : Matrix (Fin r) (Fin r) F) (μ : K) (δ : Derivation F K K), GeneralType F K → NumberFieldHeightOneSpectrum F K →
  LinearIndependent F ψ → adjoin F {a | ∃ i j, a = ψ i / ψ j} = ⊤ → (∀ i, δ (ψ i) = ∑ j, B i j • ψ j + μ * ψ i) → ∃ c : F, B = Matrix.scalar _ c
def IntermediateFieldGeneralType : Prop := CharZeroCondition_5 fun k L _ _ _ => ∀ (ι : Type) [Finite ι] (W : ι → IntermediateField k L), (∀ i, GeneralType k (W i)) → GeneralType k (⨆ i, W i :)
def FiniteDimensionalFinrankCondition : Prop := UniformBoundsCondition_2 fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed F → IntermediateFieldCharZeroCondition k K → NumberFieldHeightOneSpectrum k K → LeadInlCarrier F j → ∀ W : IntermediateField F L, GeneralType F W →
  ∃ C : IntermediateField k K, GeneralType k C ∧ W ≤ adjoin F (j '' C)
def SubalgebraIsTranscendenceBasis : Prop := DerivationSubringCondition fun k K σ _ _ _ _ _ => ∀ (z : σ → K) (A : Subalgebra k K) (a : K), IsTranscendenceBasis k z → A.FG → a ∈ A → a ≠ 0 → a⁻¹ ∉ A →
  ∃ (O : ValuationSubring K) (u : σ → K) (i : σ), IsTranscendenceBasisValuation k O u i ∧ (A : Set K) ⊆ O ∧ O.valuation a < 1
def IsTranscendenceBasisOverCondition : Prop := BGtPrimePrimeSetoidData fun k Ω R _ _ _ _ _ _ => IntermediateFieldCharZeroCondition k R → ∀ (τ κ : Type) [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (u : τ ⊕ κ → R) O i,
  IsTranscendenceBasis k t → IsTranscendenceBasisValuation k O u i → Over Ω O ∨ ∃ (u₀ : τ → Ω) (w : κ → R) (i₀ : τ), IsTranscendenceBasisValuation k O (Sum.elim (algebraMap Ω R ∘ u₀) w) (.inl i₀) ∧
    IsTranscendenceBasisValuation k (O.comap (algebraMap Ω R)) u₀ i₀ ∧ IooCarrierCondition (O.comap (algebraMap Ω R)) (u₀ i₀) ∧ IsTranscendenceBasis Ω w
def OverRelativeInequalityAtCondition : Prop := FrameElimCondition_2 fun k _ _ _ _ _ _ _ _ D => ∀ m > 0, ∀ g, TwoFamGenSymData D m (fun _ => 1) g → ∀ O, Over k O → BoundedByJacobianPower D O m g 1
end UniformBounds
