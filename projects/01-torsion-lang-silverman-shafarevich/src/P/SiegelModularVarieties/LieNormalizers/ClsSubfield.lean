import P.SiegelModularVarieties.LieNormalizers.TU
import P.SiegelModularVarieties.AnalyticGerms.AnalyticAtGerm

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev AlgebraicNumbersCondition (G : ℕ) := Fin G × Fin G
def padicIntIffValuation {G : ℕ} (T : Pt G) (p : AlgebraicNumbersCondition G) : ℂ := T p.1 p.2
def Over {σ : Type} (K : Subfield ℂ) (P : MvPolynomial σ ℂ) : Prop := ∀ m, P.coeff m ∈ K
def sSupAlgebraicIndependent {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ := sSup {n | ∃ j : Fin n → κ, AlgebraicIndependent K (x ∘ j)}
def OverEvalCondition {κ : Type} (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (x : ℕ → κ → ℂ) (ξ : κ → ℂ) : Prop :=
  ∀ P, Over K P → (eval ξ P = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P = 0)
def differentiableOnGtFderiv {κ : Type} {G : ℕ} (η : Pt G → κ → ℂ) (T Δ : Pt G) (k : κ) : ℂ := deriv (fun t : ℂ => η (T + t • Δ) k) 0
structure MatrixCoeffCarrier (g r M : ℕ) where
  n : ℕ
  c₀ : elimAddCases g r M
  Ω : Set (Pt (g + r))
  φ : Pt (g + r) → Fin n → ℂ
  k₀ : Subfield ℂ
  logLeFinrank : Countable k₀ ∧ F.AlgebraicNumbersImpl ≤ k₀
  op : ∀ T ∈ Ω, T ∈ detEqUniv g r ∧ co M T c₀ ≠ 0 ∧ (∀ᶠ T' in 𝓝[detEqUniv g r] T, T' ∈ Ω) ∧
    ∃ ψ : (Fin (g + r) → Fin (g + r) → ℂ) → Fin n → ℂ, AnalyticAt ℂ ψ T ∧ ∀ᶠ T' : Pt (g + r) in 𝓝[detEqUniv g r] T, φ T' = ψ T'
def MatrixCoeffCarrier.η {M : ℕ} (𝒥 : MatrixCoeffCarrier g r M) (T : Pt (g + r)) : AlgebraicNumbersCondition (g + r) ⊕ elimAddCases g r M ⊕ Fin 𝒥.n → ℂ :=
  Sum.elim (padicIntIffValuation T) (Sum.elim (F.totalDegreeEqAeval (co M) 𝒥.c₀ T) (𝒥.φ T))
def MatrixCoeffCarrier.SequenceOfBlowupsCondition {M : ℕ} (𝒥 : MatrixCoeffCarrier g r M) : Prop :=
  ∀ (z : ℕ) (ξ : AlgebraicNumbersCondition (g + r) ⊕ elimAddCases g r M ⊕ Fin 𝒥.n → ℂ) (D : Fin z → Derivation ℚ ℂ ℂ) (C : Subfield ℂ),
    (∀ t, t ∈ C ↔ ∀ j, D j t = 0) → 𝒥.k₀ ≤ C → 0 < z →
    (∀ P, Over 𝒥.k₀ P → (∀ T ∈ 𝒥.Ω, ∀ Δ : Pt (g + r), Δ.IsSymm → eval (Sum.elim (𝒥.η T) (differentiableOnGtFderiv 𝒥.η T Δ)) P = 0) →
      ∀ j, eval (Sum.elim ξ fun k => D j (ξ k)) P = 0) →
    LinearIndependent ℂ (fun j k => D j (ξ (.inr (.inl k)))) →
    ∃ T ∈ 𝒥.Ω, F.totalDegreeEqAeval (co M) 𝒥.c₀ T = (fun k => ξ (.inr (.inl k))) ∧ ∃ 𝔫, SubSubmoduleCondition 𝔫 T ∧
      (∀ j, ∃ Δ ∈ evalEqCoeff 𝔫 T, differentiableOnGtFderiv (F.totalDegreeEqAeval (co M) 𝒥.c₀) T Δ = fun k => D j (ξ (.inr (.inl k)))) ∧
      minpolyIdentity 𝔫 T + z ≤ sSupAlgebraicIndependent C (fun p => ξ (.inl p)) + finrankLeMinpoly C (co M T) ∧
      (∃ T₀ ∈ submoduleSubmodule 𝔫 T, ∀ c k, co M T₀ k / co M T₀ c ∈ C) ∧
      ∀ 𝔮 T₁, IntegralIdentityLogCondition 𝔮 T₁ → F.detLog (detEqUniv g r) (co M) C T ⊆ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔮 T₁) →
        ∃ γ ∈ subgroupInProof_5 g r M, ∃ hAckBound_7, numberFieldHeight (derivationInProof γ.1) 𝔫 hAckBound_7 ∧ hAckBound_7 ≤ 𝔮 ∧ IntegralIdentityLogCondition 𝔮 (arithmeticActionImpl γ.1 T)
def ClsCondition_2 : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ r, ∃ 𝒮 : Set (MatrixCoeffCarrier g r M), 𝒮.Finite ∧ (∀ 𝒥 ∈ 𝒮, 𝒥.SequenceOfBlowupsCondition) ∧
  ∀ T ∈ detEqUniv g r, ∃ 𝒥 ∈ 𝒮, T ∈ 𝒥.Ω

def SubringCharZeroCondition_2 : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (x : ℕ → κ → ℂ), Countable K →
  (∃ ξ, OverEvalCondition K 𝒰 x ξ) ∧ ∀ ξ, OverEvalCondition K 𝒰 x ξ → (∀ᶠ m in (𝒰 : Filter ℕ), ∀ P, Over K P → eval ξ P = 0 → eval (x m) P = 0) ∧
    ∀ (κ' : Type) [Fintype κ'] (υ : κ' → ℂ), (∀ k, IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range ξ)) (υ k)) →
      ∃ y : ℕ → κ' → ℂ, OverEvalCondition K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ υ)
def MvPolynomialSpanBoundCondition : Prop := (∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (ξ finiteIndexInProof : κ → ℂ),
    (∀ P, Over K P → eval ξ P = 0 → ∑ k, eval ξ (pderiv k P) * finiteIndexInProof k = 0) →
      ∃ D : Derivation ℚ ℂ ℂ, (∀ t ∈ K, D t = 0) ∧ ∀ k, D (ξ k) = finiteIndexInProof k) ∧
  ∀ (z : ℕ) (D : Fin z → Derivation ℚ ℂ ℂ), ∃ C : Subfield ℂ, (∀ t, t ∈ C ↔ ∀ j, D j t = 0) ∧ IsAlgClosed C ∧
    (∀ (κ : Type) [Fintype κ] (P : MvPolynomial κ ℂ) (x : κ → ℂ), Over C P → ∀ j,
      D j (eval x P) = ∑ k, eval x (pderiv k P) * D j (x k)) ∧
    ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), LinearIndependent ℂ (fun j k => D j (x k)) → z ≤ sSupAlgebraicIndependent C x
def ValuationConditionSubfieldCondition : Prop := ∀ g r M c 𝒯, ValuationCondition g M c 𝒯 → ∀ (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → Pt (g + r)),
  Countable K → F.AlgebraicNumbersImpl ≤ K → (∀ m, p m ∈ detEqUniv g r) →
  (∀ p' : ℕ → Pt (g + r), (∀ m, p' m ∈ detEqUniv g r) → ∃ q ∈ detEqUniv g r, ∃ q' ∈ detEqUniv g r, ∃ c₀ tagInProof_10, co M q c₀ ≠ 0 ∧
    co M q' tagInProof_10 ≠ 0 ∧ OverEvalCondition K 𝒰 (fun m => Sum.elim (F.totalDegreeEqAeval (co M) c₀ (p m)) (F.totalDegreeEqAeval (co M) tagInProof_10 (p' m)))
      (Sum.elim (F.totalDegreeEqAeval (co M) c₀ q) (F.totalDegreeEqAeval (co M) tagInProof_10 q'))) ∧
  ∀ 𝔲 (D : distLeAdd g r M 𝔲), (∀ q ∈ detEqUniv g r, ∀ c₀, co M q c₀ ≠ 0 →
      OverEvalCondition K 𝒰 (fun m => F.totalDegreeEqAeval (co M) c₀ (p m)) (F.totalDegreeEqAeval (co M) c₀ q) → D.subfieldInProof_3 K 𝒰 p q) ∧
    ∀ q, D.subfieldInProof_3 K 𝒰 p q → (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ D.detLog K q) ∧ ∀ q', D.subfieldInProof_3 K 𝒰 p q' → D.detLog K q' = D.detLog K q
def ValuationConditionAnalyticOnNhd : Prop := ∀ g r M c 𝒯, ValuationCondition g M c 𝒯 → ∀ 𝔲 (D : distLeAdd g r M 𝔲) 𝔮,
  detNeAlgebraMap g 𝔲 ≤ 𝔮 → ∀ p, IntegralIdentityLogCondition 𝔮 p →
  ∃ (β : (Fin (D.aevalLeMul p) → ℂ) → Pt (g + r)) (ρ : ℝ), 0 < ρ ∧ (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) (Metric.ball 0 ρ)) ∧
    ∀ w ∈ Metric.ball (0 : Fin (D.aevalLeMul p) → ℂ) ρ, IntegralIdentityLogCondition 𝔮 (β w) ∧ β w ∈ D.detLog F.AlgebraicNumbersImpl p ∧
      ∀ y, Matrix.of (fderiv ℂ (fun w i j => β w i j) w y) ∈ evalEqCoeff (detNeAlgebraMap g 𝔲) (β w) → y = 0

def MvPolynomialTotalDegreeCondition_35 : Prop := ∀ (g r M δ : ℕ) (c ε : ℝ) (ι L κ β : Type) [Fintype ι] [Fintype L] [Fintype κ] [Fintype β],
  0 < M → 0 < c → 0 < ε → ∃ C : ℝ, ∀ (X : ℝ) (S : Finset (Pt (g + r))) (v : Pt (g + r) → ι → ℤ)
    (f : β → MvPolynomial (elimAddCases g r M) ℂ) (R : L → MvPolynomial (ι ⊕ AlgebraicNumbersCondition (g + r)) ℂ), 1 ≤ X →
    (∀ k, (f k).totalDegree ≤ δ) → (∀ l, (R l).totalDegree ≤ δ) →
    (∀ p ∈ S, MorGtSubmoduleCondition c p ∧ (∀ k, eval (co M p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun e => (v p e : ℂ)) (padicIntIffValuation p)) (R l) = 0) ∧ ∀ e, |(v p e : ℝ)| ≤ X) →
    (∀ p' ∈ S, ∃ A : κ → AlgebraicNumbersCondition (g + r) → ℤ, (∀ k j, |(A k j : ℝ)| ≤ X) ∧
      (∀ Δ T : Pt (g + r), Δ.IsSymm → T.IsSymm → (∀ k, ∑ j, (A k j : ℂ) * padicIntIffValuation Δ j = 0) →
        (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (padicIntIffValuation T)) (R l) = 0) →
          ∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (padicIntIffValuation (T + Δ))) (R l) = 0) ∧
      ∀ p ∈ S, (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (padicIntIffValuation p)) (R l) = 0) → ∀ k, ‖∑ j, (A k j : ℂ) * padicIntIffValuation p j‖ ≤ X) →
    C * X ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → Pt (g + r)) (d : ℂ → ι → ℂ), MetricBallCondition_3 T ∧ OpensDifferentiableAtToMulData d ∧ T 0 = p ∧
      (d 0 = fun e => (v p' e : ℂ)) ∧ MvPolynomialMetricCondition 1 d ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (padicIntIffValuation (T t))) (R l) = 0
def bMemV {G : ℕ} (U : Set (matrixSymplecticGroup G ℂ)) (T : Pt G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => matrixInProof_36 T * A * matrixInProof_37 T) '' U))
def rNeDistBound {G : ℕ} (U : Set (matrixSymplecticGroup G ℂ)) (T : Pt G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => (matrixInProof_36 T * A, A * matrixInProof_37 T)) '' U))
def DifferentiableDimCondition : Prop := ∀ g r, (∀ (𝔥 : Lie (g + r)) T₀, IntegralIdentityLogCondition 𝔥 T₀ →
    (∀ T ∈ detEqUniv g r, IntegralIdentityLogCondition 𝔥 T ↔ bMemV (integralBound 𝔥) T ≤ bMemV (integralBound 𝔥) T₀ ∧ rNeDistBound (integralBound 𝔥) T ≤ rNeDistBound (integralBound 𝔥) T₀) ∧
    (∀ T Δ : Pt (g + r), fromBlocks 0 Δ 0 0 ∈ integralBound 𝔥 →
      bMemV (integralBound 𝔥) (T + Δ) = bMemV (integralBound 𝔥) T ∧ rNeDistBound (integralBound 𝔥) (T + Δ) = rNeDistBound (integralBound 𝔥) T) ∧
    matrixInProof_36 T₀ * grImpl T₀ * matrixInProof_37 T₀ = 0 ∧ ∀ Δ : Pt (g + r),
      (matrixInProof_36 Δ - matrixInProof_36 0) * grImpl T₀ * matrixInProof_37 T₀ + matrixInProof_36 T₀ * grImpl T₀ * (matrixInProof_37 Δ - matrixInProof_37 0) = (-2 * I) • Δ) ∧
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ (𝔥 : Lie (g + r)) T, MorGtSubmoduleCondition c T → IntegralIdentityLogCondition 𝔥 T →
    ∃ Y ∈ integralBound 𝔥, ∀ i j, ‖(fromBlocks 0 T 0 0 : matrixSymplecticGroup (g + r) ℂ) i j - Y i j‖ ≤ C
def MvPolynomialEvalCondition_20 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (μ : ℕ), ∃ (n : ℕ) (P : Fin n → MvPolynomial (ι × κ) ℂ),
  ∀ x : ι → κ → ℂ, ((∀ l, eval (fun e => x e.1 e.2) (P l) = 0) ↔ (Set.range x).finrank ℂ ≤ μ) ∧
    ((Set.range x).finrank ℂ = μ → ∀ y : ι → κ → ℂ,
      (∀ l, ∑ e, eval (fun e => x e.1 e.2) (pderiv e (P l)) * y e.1 e.2 = 0) →
        ∀ a : ι → ℂ, ∑ i, a i • x i = 0 → ∑ i, a i • y i ∈ Submodule.span ℂ (Set.range x))
def LieMvPolynomialCondition_5 : Prop := ∀ g r (𝔩 : Lie (g + r)) T₀, SubSubmoduleCondition 𝔩 T₀ → ∃ 𝒬 : Set (MvPolynomial (AlgebraicNumbersCondition (g + r)) ℂ),
  (∀ P ∈ 𝒬, ∀ T ∈ submoduleSubmodule 𝔩 T₀, eval (padicIntIffValuation T) P = 0) ∧
    ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => eval (padicIntIffValuation (T₀ + t • Δ)) P) 0 = 0) → Δ ∈ evalEqCoeff 𝔩 T₀
def LieIntegralBoundCondition_2 : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔥 : Lie (g + r)) T N, MorGtSubmoduleCondition c T → IntegralIdentityLogCondition 𝔥 T → TotalDegreeCondition 𝔥 N →
  ∃ (h l : idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) → matrixSymplecticGroup (g + r) ℤ), (∀ k i j, |h k i j| ≤ (N + 2) ^ e ∧ |l k i j| ≤ (N + 2) ^ e) ∧
    integralBound 𝔥 = Submodule.span ℂ (Set.range fun k => toC (derivationInProof (h k))) ∧
    ∀ Y, Y ∈ integralBound 𝔥 ↔ ∀ k, (toC (derivationInProof (l k)) * Y).trace = 0
def SubringClosedCondition_3 : Prop := subringInProof_10 fun g r M 𝔲 D => ∀ V (Z : mvPowerSeries_2 g r M 𝔲) (T : ℂ → Pt (g + r)), F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity V →
  MetricBallCondition_3 T → T 0 ∈ Z.idealMvPowerSeries → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) → (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) →
  (∀ 𝔩, SubSubmoduleCondition 𝔩 (T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ submoduleSubmodule 𝔩 (T 0)) →
    MvPolynomialMetricCondition (1 + minpolyIdentity (𝔩 ⊓ lieInProof_2 𝔲 (T 0)) (T 0)) (existsNeZeroInjective T)) → D.ClosedConditionDimCondition V (T 0)
def SubmoduleInrInlCondition : Prop := subringInProof_10 fun g r _ _ D => ∀ V, F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity V → ∀ p ∈ detEqUniv g r,
  (∀ p' ∈ detEqUniv g r, IdealIndRenameBindData (D.θ p) (D.θ p') → D.aevalIdentity_2 p' = D.aevalIdentity_2 p ∧ (D.ClosedConditionDimCondition V p' → D.ClosedConditionDimCondition V p)) ∧
  ∀ γ, baseVarInProof γ → F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity (arithmeticActionImpl γ.1 '' V) ∧ D.aevalIdentity_2 (arithmeticActionImpl γ.1 p) = arithmeticActionImpl γ.1 '' D.aevalIdentity_2 p ∧
    (D.ClosedConditionDimCondition (arithmeticActionImpl γ.1 '' V) (arithmeticActionImpl γ.1 p) → D.ClosedConditionDimCondition V p)
def NumberFieldSubmoduleCondition : Prop := subringInProof_10 fun g r _ _ D => F.ClosedDimCondition (detEqUniv g r) D.θ D.aevalIdentity_2 D.EncArrTopEncData

def ModelSpecCondition_5 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ,
  F.ModelInProof X θ 𝒯 → F.Spec X θ subMembershipSubalgebra sp EncArrTopEncData ζ → F.ClosedDimCondition X θ sp EncArrTopEncData → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  ∀ V, F.ClosedImpl X (F.mvPolynomialIsHomogeneous_3 θ E) V → ∀ c k : ℕ,
    {S | ∃ p ∈ V, (∀ c₀ i, IsAlgebraic E (F.totalDegreeEqAeval θ c₀ p i)) ∧ ¬ F.ClosedConditionDimCondition X θ sp V p ∧ S = sp p ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ p', F.ClosedConditionDimCondition_2 X θ σ p p' → ∀ d, F.IntermediateFieldFiniteDimensional E d (θ p') →
        EncArrTopEncData (sp p') (c * d ^ k)}.Finite
def finrankStrictBound (r n : ℕ) : Matrix (Fin r) (Fin (r + n)) ℚ := Matrix.of fun i j => if Fin.castAdd n i = j then 1 else 0
def supIdentity {n : ℕ} (T : Pt (g + r)) (w : Fin n → ℂ) : Pt (g + (r + n)) :=
  pull (finrankStrictBound r n) T + distBound_6 g (diagonal (Fin.addCases (fun _ => 0) w))
def DerivationIntermediateFieldCondition (cls : MvPolynomialSubringCondition) : Prop := ∀ g r M 𝔲 V, cls g r M 𝔲 V → (∀ S ∈ 𝔲, S.IsSymm) → (∀ V' ⊆ V, cls g r M 𝔲 V') ∧
  (∃ 𝔮 T, IntegralIdentityLogCondition 𝔮 T ∧ detNeAlgebraMap g 𝔲 ≤ 𝔮 ∧ V ∩ detEqUniv g r ⊆ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔮 T) ∧ cls g r M 𝔲 (fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔮 T))) ∧
  (∀ 𝔮 subgroupSubmoduleSubmodule 𝔟 T, IntegralIdentityLogCondition subgroupSubmoduleSubmodule T → subgroupSubmoduleSubmodule ≤ 𝔮 → IntegralIdentityLogCondition 𝔮 T → V = fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔮 T) → 𝔟 ≤ subgroupSubmoduleSubmodule → subgroupSubmoduleSubmodule ≤ 𝔟.normalizer →
    detNeAlgebraMap g 𝔲 ≤ 𝔟 → ∃ lieInProof_139 subInProof_23, LieSubNormalizerClsData subgroupSubmoduleSubmodule 𝔟 lieInProof_139 subInProof_23 ∧ cls g r M subInProof_23 V) ∧
  ∀ n (subInProof_188 : Sub (r + n)), (∀ S', S' ∈ subInProof_188 ↔ ∃ S ∈ 𝔲, S' = (finrankStrictBound r n)ᵀ * S * finrankStrictBound r n) →
    ∃ 𝔮 T₀, IntegralIdentityLogCondition 𝔮 T₀ ∧ detNeAlgebraMap g subInProof_188 ≤ 𝔮 ∧ cls g (r + n) M subInProof_188 (fixedFieldMemIcc (subgroupInProof_5 g (r + n) M) (submoduleSubmodule 𝔮 T₀)) ∧
      ∀ T ∈ V ∩ detEqUniv g r, ∃ γ ∈ subgroupInProof_5 g r M, ∀ w : Fin n → ℂ, IntegralIdentityLogCondition 𝔮 (supIdentity (arithmeticActionImpl γ.1 T) w)
def AddSubgroupRowCondition : Prop := DerivationIntermediateFieldCondition ForAllDataInProof
def BallAlgebraicIndependentCondition : Prop := ∀ cls, DerivationIntermediateFieldCondition cls → NumberFieldMvPolynomialCondition_34 cls → SubringPullCondition cls
def IsAlgClosedAlgCondition : Prop := subringInProof_10 fun g r M 𝔲 D => ∀ (n : ℕ) (subInProof_188 : Sub (r + n)) (D' : distLeAdd g (r + n) M subInProof_188) (κ : Fin n → ℂ),
  (∀ S', S' ∈ subInProof_188 ↔ ∃ S ∈ 𝔲, S' = (finrankStrictBound r n)ᵀ * S * finrankStrictBound r n) →
  AlgebraicIndependent ℚ κ → ∀ (K : Subfield ℂ) (w : ℕ → Fin n → ℂ), IsAlgClosed K → (∀ j, κ j ∈ K) →
  (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) → (∀ k j, ex (w k j / 2) = κ j + k) →
  (∀ k, ∃ (π : elimAddCases g (r + n) M → elimAddCases g r M) (t : elimAddCases g (r + n) M → ℂ), (∀ i, t i ∈ K) ∧
    ∀ T ∈ detEqUniv g r, supIdentity T (w k) ∈ detEqUniv g (r + n) ∧ ∀ i, co M (supIdentity T (w k)) i = co M T (π i) * t i) ∧
  ∀ T ∈ detEqUniv g r, (∀ k, D'.aevalLeMul (supIdentity T (w k)) = finrankLeMinpoly K (D.θ T) + n ∧
      minpolyIdentity (lieInProof_2 subInProof_188 (supIdentity T (w k))) (supIdentity T (w k)) ≤ minpolyIdentity (lieInProof_2 𝔲 T) T + n) ∧
    ∃ k, minpolyIdentity (lieInProof_2 𝔲 T) T + n ≤ minpolyIdentity (lieInProof_2 subInProof_188 (supIdentity T (w k))) (supIdentity T (w k))
def ClsCondition : Prop := ∀ cls, DerivationIntermediateFieldCondition cls → SubringPullCondition cls → UnivSubgroupCondition cls

def ValuationConditionDifferentiableOn : Prop := ∀ g r M c 𝒯, ValuationCondition g M c 𝒯 → ∀ (f : Pt (g + r) → ℂ) (e N : ℕ) (C : ℝ),
  DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T)) {T | Matrix.of T ∈ detEqUniv g r} →
  (∀ T ∈ detEqUniv g r, ∀ T' ∈ detEqUniv g r, ∀ s : ℂ, co M T' = s • co M T → f T' = s ^ e * f T) →
  (∀ T ∈ detEqUniv g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ‖f T‖ ≤ C * X ^ N * ‖co M T‖ ^ e) →
  F.ClosedImpl (detEqUniv g r) (F.isHomogeneousIdentity (co M)) {T ∈ detEqUniv g r | f T = 0}
def BijOnClosedCondition : Prop := ∀ (A A' : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (subMembershipSubalgebra : Set A → Prop) (X' : Set A') (𝓕' : Set (A' → ℂ))
  (setInProof_3 : Set A' → Prop) (φ : Set A → Set A'), F.EmptyClosedUnionDimData X' 𝓕' → F.ClosedConditionIsLeastCondition X' 𝓕' setInProof_3 → subMembershipSubalgebra X →
  (∀ W W₁, φ (W ∪ W₁) = φ W ∪ φ W₁) → φ ∅ = ∅ →
  Set.BijOn φ {W | F.ClosedImpl X 𝓕 W} {W' | F.ClosedImpl X' 𝓕' W' ∧ W' ⊆ φ X} →
  (∀ W W₁, F.ClosedImpl X 𝓕 W → F.ClosedImpl X 𝓕 W₁ → F.ClosedImpl X 𝓕 (W ∪ W₁)) → F.ClosedImpl X 𝓕 ∅ →
  (∀ S, subMembershipSubalgebra S ↔ F.ClosedImpl X 𝓕 S ∧ setInProof_3 (φ S)) →
  F.EmptyClosedUnionDimData X 𝓕 ∧ F.ClosedConditionIsLeastCondition X 𝓕 subMembershipSubalgebra ∧ F.chains X 𝓕 X = F.chains X' 𝓕' (φ X) ∧
    ((∀ V', F.Subvariety X' 𝓕' V' → V' ⊆ φ X → {W | F.Optimal X' 𝓕' setInProof_3 V' W}.Finite) → F.ClosedConditionCondition_2 X 𝓕 subMembershipSubalgebra)
def ForAllDataSubgroupConditionCondition : Prop := UnivSubgroupCondition ForAllDataInProof → SubgroupCondition_4
def ForAllDataCondition_8 : Prop := UnivSubgroupCondition SubmoduleSpanCondition_34 → SubgroupAevalIdentityCondition
theorem clsInProof_7 (h : UnivSubgroupCondition ForAllDataInProof) : UnivSubgroupCondition SubmoduleSpanCondition_34 := fun g =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b r 𝔲 D V c _ => h₁ M a b r 𝔲 D V c trivial⟩
end OptimalSubvarieties
