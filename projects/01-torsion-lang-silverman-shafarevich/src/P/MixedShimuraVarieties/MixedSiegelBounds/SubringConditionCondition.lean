import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelModularVarieties.UniformOptimalBounds.UnivDimCondition
import P.SiegelModularVarieties.LieNormalizers.ClsSubfield
import P.SiegelModularVarieties.TangentSpaceHeights.GermPosLog

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds
open SiegelModularVarieties OptimalSubvarieties Matrix Complex MvPolynomial
open SiegelOptimalBounds (ContainsSpecialLinearImpl E iteratedTower)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast ht logDiscr_2 submoduleInProof_3 NotInPrimeSubalgebraCondition rtImpl MvPolynomialAevalCondition matrixInProof_2 MetricBallCondition_4 DimFinrankCondition LieTCondition SubValuationSubringCondition IsSymmSubCondition tendstoGtAtTop_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def subringInProof (k g M : ℕ) : Prop := 0 < M ∧ (E k (g + 65536)).factorial ∣ M
structure PureGoodValuationConditionLieData (g M b : ℕ) : Prop where
  pure : SiegelOptimalBounds.ValuationConditionSubringCondition_3 g M b ∧ SiegelOptimalBounds.SubalgebraSubIffCondition_2 g M b
  good : OptimalSubvarieties.ValuationCondition g M (1 / N.polynomialIdentity g) (univFilter_2 g M)
  low : ∀ τ : Pt g, MatrixIsSymmHermiteHermiteData (1 / N.polynomialIdentity g) τ → ∀ y, Real.exp (-(b * (1 + relBoundArithmeticAction τ))) ≤ ‖ringHomBound M τ y‖ ∧ ‖ringHomBound M τ y‖ ≤ b
  rel : ∀ (f : Option (SequenceOfBlowupsCondition.matrixInProof_34 g) → toLexInProof g M) (c : Fin (g + 2) → toLexInProof g M), ∃ P : MvPolynomial (Option (SequenceOfBlowupsCondition.matrixInProof_34 g) ⊕ Fin (g + 2)) ℤ,
    P ≠ 0 ∧ IntegralClosureBounds.submoduleInProof_10 P b (2 ^ b) ∧ ∀ τ ∈ pNeEval g, ∀ (z : Fin g → ℂ) (s s' : ℂ),
      aeval (Sum.elim (fun i => s * spanBound M τ (f i)) fun j => s' * tendstoGtAtTop_2 M τ (c j) z) P = 0
def SubringSubCondition_2 : Prop := ∀ g M, subringInProof 6 g M → PureGoodValuationConditionLieData g M (E 95 M)
def repEqTop (g r M R : ℕ) : Prop := E 95 M ≤ R ∧ g + r ≤ R
def MatrixPosCardBitsData {M : ℕ} {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) (R : ℕ) : Prop :=
  repEqTop g r M R ∧ D.n ≤ R ∧ (∀ i, (D.α i).degree ≤ R) ∧ SubmoduleSpanCondition 𝔲 R
def SubringCondition_11 (k : ℕ) (P : ∀ (g r M : ℕ) (𝔲 : Sub r), distLeAdd g r M 𝔲 → ℕ → Prop) : Prop :=
  ∀ g M, subringInProof k g M → ∀ r 𝔲 D R, MatrixPosCardBitsData D R → P g r M 𝔲 D R

def NumberFieldFinrankCondition_4 {ι : Type} [Fintype ι] (x : ι → ℂ) (d : ℕ) (t : ℝ) : Prop := ∃ (k : snocLast) (_ : NumberField k) (y : ι → k),
  Module.finrank ℚ k ≤ d ∧ (∀ i, (y i : ℂ) = x i) ∧ ht y ≤ t
def MatrixAttributeFromColsData {μ κ : Type} (R : ℕ) (𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)) : Prop :=
  ∀ F ∈ 𝒢, IntegralClosureBounds.submoduleInProof_10 F R (2 ^ R) ∧ ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k
def ZModTailDistSigData {A μ κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)) (a : μ → ℂ) : Set A :=
  {p ∈ X | ∀ F ∈ 𝒢, aeval (Sum.elim a (θ p)) F = 0}
def MvPolynomialUnivCondition {A κ : Type} (θ : A → κ → ℂ) (w ω : ℕ) (W : Set A) : Prop := ∀ c : Fin (w + 2) → κ,
  ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ SiegelOptimalBounds.SubfieldWittVectorCondition Set.univ ω P ∧ ∀ p ∈ W, eval (θ p ∘ c) P = 0

def SubringValuationCondition {σ : Type} (R : ℕ) (S : σ → ℂ) (q : Ideal (MvPolynomial σ ℂ)) : Prop := q.IsPrime ∧ (∀ P ∈ q, eval S P = 0) ∧
  ∀ f : MvPolynomial σ ℤ, IntegralClosureBounds.submoduleInProof_10 f R (2 ^ R) → aeval S f = 0 → map (Int.castRingHom ℂ) f ∈ q
def ContainsSpecialLinearCardCondition_3 : Prop := ∀ (α β : Type) [Fintype α] [Fintype β] (R : ℕ), ContainsSpecialLinearImpl R → Fintype.card α ≤ R → Fintype.card β ≤ R →
  ∀ (a : α → ℂ) (b : β → ℂ) q', SubringValuationCondition (E 2 R) a q' → ∃ q, SubringValuationCondition R (Sum.elim a b) q ∧ ∀ P, rename Sum.inl P ∈ q ↔ P ∈ q'
def ContainsSpecialLinearCardCondition_2 : Prop := ∀ (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ] (R : ℕ), ContainsSpecialLinearImpl R → Fintype.card α ≤ R →
  Fintype.card β ≤ R → Fintype.card γ ≤ R → ∀ (a : α → ℂ) (b : β → ℂ) (e : γ → β) d (H : ℝ), NumberFieldFinrankCondition_4 a d H →
  (∀ q, SubringValuationCondition R (Sum.elim a b) q → (∀ i, X (.inl i) - C (a i) ∈ q) → ∀ j, X (.inr (e j)) - C (b (e j)) ∈ q) →
    NumberFieldFinrankCondition_4 (Sum.elim a (b ∘ e)) (E 4 R * d) (E 4 R * (H + 1))
def SubringMvPolynomialCondition_2 : Prop := ∀ g M, subringInProof 6 g M → ∀ r R, repEqTop g r M R → ∀ c₀ : elimAddCases g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (elimAddCases g r M)) ℤ),
  (∀ f ∈ 𝓔, IntegralClosureBounds.submoduleInProof_10 f (E 9 R) (2 ^ E 9 R) ∧ ∀ T ∈ detEqUniv g r, OptimalSubvarieties.co M T c₀ ≠ 0 →
    aeval (fun o : Option (elimAddCases g r M) => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) (F.totalDegreeEqAeval (OptimalSubvarieties.co M) c₀ T)) f = 0) ∧
  ∀ x : elimAddCases g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (elimAddCases g r M) => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) x) f = 0) → subalgebraMvPolynomial (univFilter_2 g M) x →
    ∃ T ∈ detEqUniv g r, OptimalSubvarieties.co M T c₀ ≠ 0 ∧ F.totalDegreeEqAeval (OptimalSubvarieties.co M) c₀ T = x

def MorGtSubringCondition (T : Pt (g + r)) : Prop := T ∈ detEqUniv g r ∧ N.MatrixDiagonalCondition (rankLeMinpoly T) ∧ (∀ i j, |morGt T i j| ≤ 1) ∧ ∀ i j, |(ssImpl T i j).re| ≤ 1
def CondSuccCondition (b : ℕ) (T : Pt (g + r)) : Prop := T ∈ detEqUniv g r ∧ ∃ T₀, MorGtSubringCondition T₀ ∧ ∀ i j, ‖T i j - T₀ i j‖ ≤ 1 / b
def SubringMvPolynomialCondition_5 : Prop := ∀ g M, subringInProof 6 g M → ∀ r R, repEqTop g r M R → ∀ (δ e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ)
  (S : Finset (Pt (g + r))) (v : Pt (g + r) → ι → ℤ) (f : β → MvPolynomial (elimAddCases g r M) ℂ)
  (Q : L → MvPolynomial (ι ⊕ AlgebraicNumbersCondition (g + r)) ℂ), 0 < e → 1 ≤ Y → (∀ k, SiegelOptimalBounds.SubfieldWittVectorCondition Set.univ δ (f k)) →
  (∀ l, (Q l).totalDegree ≤ δ) → (∀ p ∈ S, CondSuccCondition R p ∧ (∀ k, eval (OptimalSubvarieties.co M p) (f k) = 0) ∧
    (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (padicIntIffValuation p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
  iteratedTower (Fintype.card ι + 40) (δ + e + Fintype.card ι + E 9 R) * Y ^ (1 / (e : ℝ)) < S.card →
  ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → Pt (g + r)) (d : ℂ → ι → ℂ), MetricBallCondition_3 T ∧ OpensDifferentiableAtToMulData d ∧ T 0 = p ∧
    (d 0 = fun i => (v p' i : ℂ)) ∧ MvPolynomialMetricCondition 1 d ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (∀ k, eval (OptimalSubvarieties.co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (padicIntIffValuation (T t))) (Q l) = 0

def SubringConditionUnivCondition : Prop := SubringCondition_11 7 fun g r _ _ D R => ∀ (g₁ r₁ e : ℕ) V, g₁ ≤ g → r₁ ≤ r → 0 < e → e ≤ R →
  SiegelOptimalBounds.MvPolynomialEvalCondition_5 (detEqUniv g r) D.θ Set.univ R V → ∀ s ∈ detEqUniv g₁ r₁, ∀ (k N : ℕ) (S : Finset (Pt (g + r))), 1 ≤ N →
    (∀ p ∈ S, p ∈ V ∧ F.dim (detEqUniv g r) D.isHomogeneousIdentity (D.aevalIdentity_2 p) = k ∧ ∃ 𝔥, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership s p) ∧ TotalDegreeCondition 𝔥 N ∧
      ∀ T ∈ detEqUniv g r, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership s T) → T ∈ D.aevalIdentity_2 p) →
    (∀ p ∈ S, ∀ q ∈ S, IdealIndRenameBindData (D.θ p) (D.θ q) → p = q) → E 30 R * (N : ℝ) ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, D.ClosedConditionDimCondition V p
def SubringConditionMvPolynomial_2 : Prop := SubringCondition_11 7 fun g r M 𝔲 D R => ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), MatrixAttributeFromColsData R 𝒢 →
  ∀ (k k₁ : snocLast) [NumberField k] [NumberField k₁] (a : Fin μ → k), ∀ T ∈ ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 fun i => (a i : ℂ),
    ∀ y (t : ℝ), ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k → (∀ i, rtImpl (D.θ T) i ∈ k) → MvPolynomialAevalCondition M T k₁ y → matrixInProof_2 M 𝔲 T →
      MetricBallCondition_4 𝔲 (ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 fun i => (a i : ℂ)) T → submoduleInProof_3 k (DimFinrankCondition M 𝔲 T) t →
      ht y ≤ E 30 R * (logDiscr_2 k + t + Module.finrank ℚ k + ht a)
def SubringSubCondition_5 : Prop := ∀ g M, subringInProof 8 g M → ∀ r R, repEqTop g r M R → ∃ c ≤ E 130 R, ∀ A : ℝ, 2 ≤ A → ∀ R' : ℕ, R ≤ R' → A ≤ R' →
  ∀ (𝔲 : Sub r) (T T' : Pt (g + r)) (k : snocLast) [NumberField k] y y', IsSymmSubCondition 𝔲 → MvPolynomialAevalCondition M T k y → MvPolynomialAevalCondition M T' k y' →
    (submoduleInProof_3 k (NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T'))) (ht y / A + A ^ c) ∨ LieTCondition 𝔲 (A ^ c) T T') ∧
    (submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T')) O ∧
      (T' ∉ fixedFieldMemIcc (subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T) ∨ DimFinrankCondition M 𝔲 T' O)) (ht y / A + A ^ c) ∨ SubValuationSubringCondition 𝔲 (E 170 R') T')
def SubringNumberFieldCondition_2 : Prop := ∀ g M, subringInProof 7 g M → ∀ r R, repEqTop g r M R → ∀ (T : Pt (g + r)) (k : snocLast) [NumberField k] y, MvPolynomialAevalCondition M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ OptimalSubvarieties.subDep T) ∧ TotalDegreeCondition 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ E 40 R
def SubringConditionAevalIdentity_2 : Prop := SubringCondition_11 7 fun g r _ _ D R => ∀ p ∈ detEqUniv g r, ∀ d (t : ℝ), NumberFieldFinrankCondition_4 (rtImpl (D.θ p)) d t →
  ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ E 45 R ∧ D.EncArrTopEncData (D.aevalIdentity_2 p) N
def SubringConditionMvPolynomial : Prop := SubringCondition_11 8 fun g r M 𝔲 D R => ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), MatrixAttributeFromColsData R 𝒢 →
  ∀ a d (H t : ℝ), ∀ p ∈ ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a, NumberFieldFinrankCondition_4 a d H → NumberFieldFinrankCondition_4 (Sum.elim a (rtImpl (D.θ p))) d t →
    ¬ D.ClosedConditionDimCondition (ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a) p → NumberFieldFinrankCondition_4 (Sum.elim a (rtImpl (D.θ p))) d ((d + H + 2) ^ E 350 R) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : Pt (g + r)) (𝔫 : Lie (g + r)), (∀ i, σ (a i) = a i) ∧ σ (mvPolynomialInProof_7 M) = mvPolynomialInProof_7 M ∧
        F.ClosedConditionDimCondition_2 (detEqUniv g r) D.θ σ p p' ∧ OptimalSubvarieties.SubSubmoduleCondition 𝔫 p' ∧ detNeAlgebraMap g 𝔲 ≤ 𝔫 ∧ OptimalSubvarieties.submoduleSubmodule 𝔫 p' ⊆ OptimalSubvarieties.submoduleSubmodule (lieInProof_2 𝔲 p') p' ∧
        Module.finrank ℚ 𝔲 < OptimalSubvarieties.minpolyIdentity 𝔫 p' ∧ TotalDegreeCondition 𝔫 (E 350 R)
def SubringSubCondition_7 : Prop := SubringConditionUnivCondition → SubringConditionMvPolynomial_2 → SubringSubCondition_5 → SubringConditionMvPolynomial
def SubringSubCondition_6 : Prop := ∀ g M, subringInProof 6 g M → ∀ r R, repEqTop g r M R → ∀ (𝔲 : Sub r) (𝔫 : Lie (g + r)) T, OptimalSubvarieties.SubSubmoduleCondition 𝔫 T → detNeAlgebraMap g 𝔲 ≤ 𝔫 → TotalDegreeCondition 𝔫 R →
  ∃ (𝔮 𝔟 lieInProof_139 : Lie (g + r)) (subInProof_23 : Sub r) (D₁ : distLeAdd g r M subInProof_23) (γ : submoduleAddSubmonoid (g + r)), OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T ∧ detNeAlgebraMap g 𝔲 ≤ 𝔟 ∧
    OptimalSubvarieties.submoduleSubmodule 𝔟 T = OptimalSubvarieties.submoduleSubmodule 𝔫 T ∧ LieSubNormalizerClsData 𝔮 𝔟 lieInProof_139 subInProof_23 ∧ MatrixPosCardBitsData D₁ (E 20 R) ∧ baseVarInProof γ ∧
    ∀ 𝔩 ∈ ({𝔮, 𝔟, lieInProof_139} : Set (Lie (g + r))), ∃ lieInProof_138, numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138 ∧ SubmoduleSpanCondition lieInProof_138.toSubmodule (E 20 R)

def SubringConditionNcardCondition : Prop := SubringCondition_11 7 fun g r _ _ D R => ∀ N, {S | D.subMembershipSubalgebra S ∧ D.EncArrTopEncData S N}.ncard ≤ (N + 2) ^ E 30 R ∧
  ∀ S, D.subMembershipSubalgebra S → D.EncArrTopEncData S N → MvPolynomialUnivCondition D.θ (F.dim (detEqUniv g r) D.isHomogeneousIdentity S) ((N + 2) ^ E 30 R) S
def SubringLieCondition : Prop := ∀ g M, subringInProof 8 g M → ∀ r R, repEqTop g r M R → ∀ (𝔥 : Lie (g + r)) T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T → TotalDegreeCondition 𝔥 R →
  ∃ μ ≤ E 180 R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ elimAddCases g r M) ℤ)), MatrixAttributeFromColsData (E 180 R) 𝒢 ∧
    NumberFieldFinrankCondition_4 ρ (E 180 R) (E 180 R) ∧ fixedFieldMemIcc (subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule 𝔥 T) = ZModTailDistSigData (detEqUniv g r) (OptimalSubvarieties.co M) 𝒢 ρ
def SubringLieCondition_5 : Prop := ∀ g M, subringInProof 9 g M → ∀ r R, repEqTop g r M R → ∀ (𝔮 𝔟 lieInProof_139 : Lie (g + r)) subInProof_23 (γ : submoduleAddSubmonoid (g + r)) a,
  LieSubNormalizerClsData 𝔮 𝔟 lieInProof_139 subInProof_23 → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 a → baseVarInProof γ →
  (∀ 𝔩 ∈ ({𝔮, 𝔟, lieInProof_139} : Set (Lie (g + r))), ∃ lieInProof_138, numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138 ∧ SubmoduleSpanCondition lieInProof_138.toSubmodule R) →
  ∃ μ ≤ E 190 R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ elimAddCases g r M × elimAddCases g r M) ℤ)), MatrixAttributeFromColsData (E 190 R) 𝒢 ∧
    NumberFieldFinrankCondition_4 ρ (E 190 R) (E 190 R) ∧ ∀ p ∈ detEqUniv g r, ∀ p' ∈ detEqUniv g r,
      (∀ F ∈ 𝒢, aeval (Sum.elim ρ fun k : elimAddCases g r M × elimAddCases g r M => OptimalSubvarieties.co M p k.1 * OptimalSubvarieties.co M p' k.2) F = 0) ↔ ∃ δ ∈ subgroupInProof_5 g r M, ∃ δ' ∈ subgroupInProof_5 g r M,
        OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 (arithmeticActionImpl δ.1 p) ∧ OptimalSubvarieties.IntegralIdentityLogCondition lieInProof_139 (arithmeticActionImpl δ'.1 p') ∧ arithmeticActionImpl δ'.1 p' ∈ OptimalSubvarieties.submoduleSubmodule 𝔟 (arithmeticActionImpl δ.1 p)

section
variable {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (subMembershipSubalgebra : Set A → Prop) (sp : A → Set A) (EncArrTopEncData : Set A → ℕ → Prop)
def MvPolynomialIsAlgebraicCondition (R c : ℕ) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), MatrixAttributeFromColsData R 𝒢 → ∀ a d (H : ℝ), NumberFieldFinrankCondition_4 a d H →
  ∀ p ∈ ZModTailDistSigData X θ 𝒢 a, (∀ i, IsAlgebraic ℚ (rtImpl (θ p) i)) → ¬ F.ClosedConditionDimCondition X θ sp (ZModTailDistSigData X θ 𝒢 a) p →
    ∃ N : ℕ, (N : ℝ) ≤ (d + H + 2) ^ c ∧ EncArrTopEncData (sp p) N
def MvPolynomialNcardCondition (R c : ℕ) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), MatrixAttributeFromColsData R 𝒢 → ∀ a d (H : ℝ), NumberFieldFinrankCondition_4 a d H →
  ∃ ω : ℕ, (ω : ℝ) ≤ (d + H + 2) ^ c ∧ {W | F.Optimal X (F.isHomogeneousIdentity θ) subMembershipSubalgebra (ZModTailDistSigData X θ 𝒢 a) W}.Finite ∧
    {W | F.Optimal X (F.isHomogeneousIdentity θ) subMembershipSubalgebra (ZModTailDistSigData X θ 𝒢 a) W}.ncard ≤ ω ∧ ∀ W, F.Optimal X (F.isHomogeneousIdentity θ) subMembershipSubalgebra (ZModTailDistSigData X θ 𝒢 a) W →
      MvPolynomialUnivCondition θ (F.dim X (F.isHomogeneousIdentity θ) W) ω W ∧ ∃ S, IsLeast {S | subMembershipSubalgebra S ∧ W ⊆ S} S ∧ EncArrTopEncData S ω
end
def SubringConditionAevalIdentity : Prop := SubringCondition_11 9 fun g r _ _ D R => MvPolynomialIsAlgebraicCondition (detEqUniv g r) D.θ D.aevalIdentity_2 D.EncArrTopEncData R (E (600 * ((g + r) ^ 2 + 2)) R)
def ModelSpecCondition_6 : Prop := ContainsSpecialLinearCardCondition_3 → ContainsSpecialLinearCardCondition_2 → SubringMvPolynomialCondition_2 → SubringConditionUnivCondition → SubringConditionAevalIdentity_2 → SubringConditionMvPolynomial → SubringSubCondition_6 → SubringLieCondition_5 → SubringConditionAevalIdentity
def ModelSpecCondition_3 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ (R c : ℕ), F.ModelInProof X θ 𝒯 →
  F.Spec X θ subMembershipSubalgebra sp EncArrTopEncData ζ → ContainsSpecialLinearImpl R → Fintype.card κ ≤ R → R ≤ c → EncArrTopEncData X c → (∀ S, subMembershipSubalgebra S → ∃ N, EncArrTopEncData S N) →
  (∀ S N N', N ≤ N' → EncArrTopEncData S N → EncArrTopEncData S N') → (∀ N, {S | subMembershipSubalgebra S ∧ EncArrTopEncData S N}.ncard ≤ (N + 2) ^ c ∧
    ∀ S, subMembershipSubalgebra S → EncArrTopEncData S N → MvPolynomialUnivCondition θ (F.dim X (F.isHomogeneousIdentity θ) S) ((N + 2) ^ c) S) →
  MvPolynomialIsAlgebraicCondition X θ sp EncArrTopEncData (E 1 R) c → MvPolynomialNcardCondition X θ subMembershipSubalgebra EncArrTopEncData R (E 3 c)
def SubringConditionCondition : Prop := SubringCondition_11 9 fun g r _ _ D R => MvPolynomialNcardCondition (detEqUniv g r) D.θ D.subMembershipSubalgebra D.EncArrTopEncData R (E (600 * ((g + r) ^ 2 + 3)) R)

end MixedSiegelBounds
