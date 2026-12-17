import P.TranscendenceValuations.TranscendenceBasisValuations.IsLocalHomAdjoin
import P.TranscendenceValuations.ReductionModPrimes.ValuationOver

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ValuationHeightToolkit Submodule Set Filter
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open DynamicalSetting (AlgebraicClosureCarrier)
section uniformMordellCountSharpEqRoot
variable {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] (p : ℕ) (y : κ → R) (C : R →+ R) (Θ F : Submodule Ω R)
def TotalDegreeCondition_2 : Prop := ∀ h ∈ F, ∃ g ∈ Θ, ∀ c : Ω, C (c • g) = C (c • ∏ i, y i ^ (p - 1)) * h
def ValuationSubringFintyCondition : Prop := (∀ g ∈ Θ, C g ∈ F) ∧ TotalDegreeCondition_2 p y C Θ F
def integrableGtNorm {L S : Type} [Field L] [Field S] {O : ValuationSubring L} (φ : O →+* S) (G : Set L) : Set S := φ '' {g | g.1 ∈ G}
end uniformMordellCountSharpEqRoot
def CharPPerfectFieldCondition (P : ∀ (_ : ℕ) (k Ω R τ κ : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ],
    (τ → Ω) → (κ → R) → (τ ⊕ κ → Derivation k R R) → (R →+ R) → Prop) : Prop :=
  ∀ (p : ℕ) (k Ω R τ κ : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ]
    [DecidableEq κ] [CharP k p] [PerfectField k] t y D₀ D C, p.Prime → frameInProof (k := k) t D₀ → frameInProof (Sum.elim (algebraMap Ω R ∘ t) y) D →
    GenLinMonPerfectFieldData p (Sum.elim (algebraMap Ω R ∘ t) y) C → P p k Ω R τ κ t y D C
def hImageDisjoint : Prop := CharPPerfectFieldCondition fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M (x : Fin M → R) θ e N a m l j J d, AlgebraicNumbersMatrixIntermediate Ω y (D <| .inr ·) x θ e N → a = Fintype.card κ + 2 → m = e * a + 1 →
  p = m * j + 1 → J + e * l = e * a * j + 1 → N ≤ J → 0 < J → l ≤ a * j → (∀ I : Option κ → Fin M, pderivDivisibility (D <| .inr ·) (x ∘ I) ≠ 0 → ∃ l', m * l + l' < p ∧ ∃ d' ∈ aevalIdentity_2 Ω x ^ l',
    ∃ P ≠ (0 : MvPolynomial (Option κ) Ω), P.IsHomogeneous (m * l + l') ∧ d * d' = MvPolynomial.aeval (x ∘ I) P) →
  TotalDegreeCondition_2 p y C (submoduleAddSubmonoid Ω (D <| .inr ·) x θ a 1 ^ J * span Ω {θ ^ (m * l) * d}) (submoduleAddSubmonoid Ω (D <| .inr ·) x θ a 1)
def CharZeroIsAlgClosedCondition : Prop := CharPPerfectFieldCondition fun p _ Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ (E V : Submodule Ω R) K ρ J, V.FG → Module.finrank Ω V < ρ → ρ ≤ J → E ≤ V → MvPolynomialReflMoveIntegerCases (D <| .inl ·) V K ρ →
  (∀ i ≤ ρ, ∀ g ∈ V ^ (J - i) * K i, C g ∈ V) → TotalDegreeCondition_2 p y C (E ^ J * K 0) E → ∃ (F : ℕ → Submodule Ω R) (n : ℕ → ℕ), F 0 = E ∧ ∀ a, n a ≤ ρ ∧ E ≤ F a ∧ F a ≤ V ∧
    ValuationSubringFintyCondition p y C (F a ^ (J - n a) * K (n a)) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def SubmoduleToLinearMapCondition : Prop := CharPPerfectFieldCondition fun p k Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ C => ∀ Θ F : Submodule Ω R, (∀ g ∈ Θ, C g ∈ F) → ∀ (L I : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
  [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) C', GenLinMonPerfectFieldData p (Z t y ι) C' → (∀ g ∈ ∏ i, Θ.map (ι i).toLinearMap, C' g ∈ ∏ i, F.map (ι i).toLinearMap) ∧
    ∀ G : Submodule k L, TotalDegreeCondition_2 p y C Θ F → span Ω G = ∏ i, Θ.map (ι i).toLinearMap → span Ω (C' '' (span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :)) = ∏ i, F.map (ι i).toLinearMap
def SubringSubmoduleCondition_2 (P : ∀ (_ : Wf AlgebraicClosureCarrier) (L σ : Type) [Field L] [Algebra AlgebraicClosureCarrier L] [subringPadicAlgCl AlgebraicClosureCarrier L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → ℕ → Submodule AlgebraicClosureCarrier L → Submodule AlgebraicClosureCarrier L → Prop) : Prop :=
  ∀ W, KillingFormToSubmoduleCondition W → ∀ (L σ : Type) [Field L] [Algebra AlgebraicClosureCarrier L] [subringPadicAlgCl AlgebraicClosureCarrier L] [Fintype σ] [DecidableEq σ] z s r G H, 0 < s → G.FG → H.FG → P W L σ z s r G H
def SubringCharZeroCondition_2 : Prop := SubringSubmoduleCondition_2 fun W L _ _ _ _ _ _ z s r G H => ∀ D, subringInProof_4 (k := AlgebraicClosureCarrier) z D → ∃ M : Submodule AlgebraicClosureCarrier L, M.FG ∧ UniformBoundedness.RelativeReductionModP.ValuationCondition W z s G {r} (fun _ => H) M ∧
  (∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [subringPadicAlgCl AlgebraicClosureCarrier Ω] [Algebra Ω L] [IsScalarTower AlgebraicClosureCarrier Ω L] (U : Submodule Ω L), U.FG → UniformBoundedness.RelativeReductionModP.ValuationCondition W z s G {r} (fun _ => H) U → (M : Set L) ⊆ U) ∧
  ∀ O, KillKillData AlgebraicClosureCarrier O → ∀ a, ∀ β ≠ (0 : L), (∃ γ < O.valuation β ^ s, ∀ g ∈ G, BoundedByJacobianPower D O (s * a) g γ) ∨ ((∀ g ∈ G, BoundedByJacobianPower D O (s * a) g (O.valuation β ^ s)) ∧
    ∀ η ∈ H, BoundedByJacobianPower D O (r * a + 1) η (O.valuation β ^ r)) → ∀ g ∈ M, BoundedByJacobianPower D O (a + 1) g (O.valuation β)
def MvPolynomialExpCondition : Prop := SubringSubmoduleCondition_2 fun W L _ _ _ _ _ _ u s r G H => ∀ (S : Type) [Field S] [Algebra AlgebraicClosureCarrier S] [subringPadicAlgCl AlgebraicClosureCarrier S] (O : ValuationSubring L) i (φ : O →+* S) (w : {j // j ≠ i} → S) (M : Submodule AlgebraicClosureCarrier L),
  IsTranscendenceBasisValuation AlgebraicClosureCarrier O u i → IooCarrierCondition O (u i) → Function.Surjective φ → IsLocalHom φ → (∀ c : AlgebraicClosureCarrier, ∃ h, φ ⟨algebraMap AlgebraicClosureCarrier L c, h⟩ = algebraMap AlgebraicClosureCarrier S c) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) →
  M.FG → (∀ g ∈ G, g ∈ O) → (∀ g ∈ H ⊔ M, u i * g ∈ O) → UniformBoundedness.RelativeReductionModP.ValuationCondition W u s G {r} (fun _ => H) M →
    UniformBoundedness.RelativeReductionModP.ValuationCondition W w s (span AlgebraicClosureCarrier (integrableGtNorm φ G)) {r} (fun _ => span AlgebraicClosureCarrier (integrableGtNorm φ ((u i * ·) '' H))) (integrableGtNorm φ ((u i * ·) '' M))
def CharZeroIsAlgClosedCondition_3 : Prop := ∀ W : Wf AlgebraicClosureCarrier, KillingFormToSubmoduleCondition W → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ filterInProof → ∀ (n : ℕ → ℕ) (T : ℕ → (Σ a, Fin (n a)) → AlgebraicClosureCarrier),
  (∀ a, ∀ᶠ p in U, valueGroupInProof (W AlgebraicClosureCarrier p) (fun i => T p ⟨a, i⟩) = 1) → ∃ T' : (Σ a, Fin (n a)) → AlgebraicClosureCarrier, (∀ a, ∃ i, T' ⟨a, i⟩ ≠ 0) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [subringPadicAlgCl AlgebraicClosureCarrier Ω] (P : MvPolynomial (Σ a, Fin (n a)) Ω) (d : ℕ →₀ ℕ), P.IsWeightedHomogeneous (fun v => Finsupp.single v.1 1) d →
      (∀ᶠ p in U, (W Ω p).valuation (P.eval (algebraMap _ Ω ∘ T p)) < 1) → P.eval (algebraMap _ Ω ∘ T') = 0
def SubmoduleAdjoinCondition : Prop := IsAlgClosedIsTranscendenceBasis AlgebraicClosureCarrier fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W : Wf AlgebraicClosureCarrier, KillingFormToSubmoduleCondition W → ∃ m > 1, ∃ (c l : ℕ) (b : Fin l → Ω) (E V : Submodule Ω R) (F : ℕ → Set R),
  V.FG ∧ E ≠ ⊥ ∧ E ≤ V ∧ adjoin Ω {a | ∃ g ∈ E, ∃ g' ∈ E, a = g / g'} = ⊤ ∧ (∀ g ∈ V, TwoFamGenSymData D m (fun _ => 1) g) ∧ (∀ p g, (g ∈ E → g ∈ W R p → g ∈ F p) ∧ (g ∈ F p → g ∈ V ∧ g ∈ W R p)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], CharZeroCondition_3 AlgebraicClosureCarrier Ω R I fun L _ _ _ _ ι => ∃ M : Submodule AlgebraicClosureCarrier L, M.FG ∧
    (∀ g ∈ M, ValuationCondition AlgebraicClosureCarrier t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in filterInProof, p % m = 1 → ∀ [subringMvPolynomial_3 (W Ω p) (W L p)] (T : Submodule (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W L p))),
      T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F p) ∧ a = submoduleInProof_2 _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ submoduleInProof_2 (W L p) '' M}
def HImageDisjointSubmoduleCondition : Prop := MatrixIsHomogeneousCondition → RelativeInequalityAtCardCondition → MvPolynomialCardCondition → NumberFieldSubfieldCondition → GeneralTypeCardCondition → GeneralTypeCardCondition_2 → CardAevalIdentityCondition → MvPolynomialEvalCondition_4 → SubmoduleFiniteDimensionalCondition → PderivDivisibilityAevalIdentity → hImageDisjoint → CharZeroIsAlgClosedCondition → SubmoduleToLinearMapCondition → SubringCharZeroCondition_2 → SubmoduleAdjoinCondition
def SubmoduleMvPolynomialCondition_4 : Prop := MatrixIsHomogeneousCondition → RelativeInequalityAtCardCondition → NumberFieldSubfieldCondition → CharZeroIsAlgClosedCondition_3 → SubmoduleAdjoinCondition → submoduleInProof_70
def ValuationSubringCondition_15 : Prop := NumberFieldSubfieldCondition → SubmoduleAdjoinCondition → SubmoduleCondition_47 AlgebraicClosureCarrier
def SubmoduleIsSaturatedCondition : Prop := ∀ (Ω L S τ κ : Type) [Field Ω] [Field L] [Field S] [Algebra AlgebraicClosureCarrier Ω] [Algebra Ω L] [Algebra AlgebraicClosureCarrier L] [IsScalarTower AlgebraicClosureCarrier Ω L] [Algebra AlgebraicClosureCarrier S]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S) (y' : κ → S) D Δ, IntermediateFieldCharZeroCondition AlgebraicClosureCarrier L →
  IsTranscendenceBasis AlgebraicClosureCarrier t → IsTranscendenceBasisValuation AlgebraicClosureCarrier O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : AlgebraicClosureCarrier, ∃ h, φ ⟨algebraMap AlgebraicClosureCarrier L c, h⟩ = algebraMap AlgebraicClosureCarrier S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) → (∀ j, ∃ h, φ ⟨y j, h⟩ = y' j) →
  subringInProof_4 (k := Ω) y D → subringInProof_4 (k := adjoin AlgebraicClosureCarrier (range s)) y' Δ → ∀ M (x : Fin M → L) (x' : Fin M → S) (ρ : S) a w c,
    (∀ h ∈ aevalIdentity_2 AlgebraicClosureCarrier x' ^ (c + Fintype.card κ + 1), ρ * h ∈ integrableGtNorm φ {g | TwoFamGenSymData D w (fun O => ht x O ^ a) g}) →
    ∀ h ∈ submoduleInProof_53 AlgebraicClosureCarrier (Δ ·) x' * aevalIdentity_2 AlgebraicClosureCarrier x' ^ c, ρ * h ∈ integrableGtNorm φ {g | TwoFamGenSymData D (w + 1) (fun O => ht x O ^ a) g}
def UniformBoundsCondition_5 : Prop := MatrixIsHomogeneousCondition → UpdateSubringCondition → SubmoduleAnalyticOnNhdCondition → RelativeInequalityAtCardCondition → MvPolynomialCardCondition → EncArrCondition → SubringCharZeroCondition_2 → MvPolynomialExpCondition → SubmoduleIsSaturatedCondition
def UniformBoundsCondition_3 : Prop := MatrixIsHomogeneousCondition → UpdateSubringCondition → RelativeInequalityAtCardCondition → SubringSubCondition → NumberFieldFinrankCondition_2 → NumberFieldSubringCondition_3 → GeneralTypeCardCondition → MvPolynomialEvalCondition_4 → SubmoduleIsSaturatedCondition → SubringMatrixCondition_3

theorem szpiro_2 (vEqZero : MatrixIsHomogeneousCondition) (uniformBounds : UpdateSubringCondition) (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) (uniformBounds_2 : RelativeInequalityAtCardCondition) (rel : MvPolynomialCardCondition) (subMembership : SubringSubCondition) (factorialBound : NumberFieldFinrankCondition_2) (sub : GeneralTypeIsAlgebraicCondition) (valuationBound_5 : IntermediateFieldIsAlgClosed) (uniformBounds_46 : AlgebraicIndependentAdjoinCondition_3) (evalIff_7 : NumberFieldSubringCondition_3) (evalEqSum : MatrixLogAddSubgroupCondition) (pow : NumberFieldSubfieldCondition)
    (cmp : GeneralTypeIntermediateField_2 → IntermediateFieldGeneralType) (overSpec : IntermediateFieldGeneralType → SubringContainsSpecialLinear_2 → FiniteDimensionalFinrankCondition) (model : GeneralTypeCardCondition) (cert : GeneralTypeCardCondition_2) (down : SubalgebraSubringCondition_3) (init : CardAevalIdentityCondition) (fin : MvPolynomialEvalCondition_4) (chartAtEqFderiv : SubmoduleFiniteDimensionalCondition) (key0Impl : PderivDivisibilityAevalIdentity) (log : EncArrCondition) (uniformBounds_79 : SubmoduleConditionValuationSubring)
    (uniformBounds_35 : SubmoduleConditionGeneralType) (add : SubmoduleConditionCondition_30) (valuationInProof_5 : ColIdentityCardCondition) (aut : SubfieldCountableCondition) (en : SubfieldAddSubmonoidCondition) (fpImpl : SubmoduleConditionUniformBounds) (heightConjectureIffRoot : UniformBoundsCondition_8) (key : hImageDisjoint) (fix : CharZeroIsAlgClosedCondition) (uniformBounds_22 : SubmoduleToLinearMapCondition) (lim : SubringCharZeroCondition_2) (res : MvPolynomialExpCondition) (pullIdentity : CharZeroIsAlgClosedCondition_3)
    (aevalEqSpan : HImageDisjointSubmoduleCondition) (colIdentity : SubmoduleMvPolynomialCondition_4) (wp : ValuationSubringCondition_15) (step : UniformBoundsCondition_5) (lift : UniformBoundsCondition_3) : SubComapBoundInfLeDepData ∧ (CharZeroGeneralTypeCondition → (GeneralTypeIntermediateField → CharZeroGeneralTypeCondition → CharZeroIntermediateFieldCondition_40) → (SubringMatrixCondition_3 → MvPolynomialSubgroupCondition_3) → SubfieldValuationSubringCondition_2 → CutOutInWeightEncardCondition → SubringCharZeroCondition → BinaryPolynomialTopCondition → CountUniformBoundsCondition →
      GT.ForAllDataPolynomialCondition → QuantitativeImpl) := by
  have totalDegreeIffEval := down model cert vEqZero factorialBound valuationBound_5 uniformBounds_46
  have s := aevalEqSpan vEqZero uniformBounds_2 rel pow model cert init fin chartAtEqFderiv key0Impl key fix uniformBounds_22 lim
  have a := add vEqZero sub totalDegreeIffEval (uniformBounds_79 (wp pow s)) uniformBounds_35
  have g := overSpec (cmp a) totalDegreeIffEval
  have f := fpImpl vEqZero sub totalDegreeIffEval evalEqSum pow (cmp a) g (en vEqZero uniformBounds_2 rel pow valuationBound_5 uniformBounds_46 valuationInProof_5 aut (colIdentity vEqZero uniformBounds_2 pow pullIdentity s))
  have l := lift vEqZero uniformBounds uniformBounds_2 subMembership factorialBound evalIff_7 model fin (step vEqZero uniformBounds aevalEqPolynomial uniformBounds_2 rel log lim res)
  refine ⟨⟨f, a, heightConjectureIffRoot uniformBounds sub totalDegreeIffEval l⟩, fun fromBlocksIdentity elimEqZero_2 evalEqZero_3 filterEqOne comp evalEqFderiv logLeFinrank hyp valuationBound_20 => ?_⟩
  have u := filterEqOne sub g (elimEqZero_2 f fromBlocksIdentity) (evalEqZero_3 l)
  exact ⟨⟨f, a, heightConjectureIffRoot uniformBounds sub totalDegreeIffEval l⟩, u, evalEqFderiv comp u, logLeFinrank (evalEqFderiv comp u), hyp valuationBound_20 sub (logLeFinrank (evalEqFderiv comp u))⟩
end UniformBounds
