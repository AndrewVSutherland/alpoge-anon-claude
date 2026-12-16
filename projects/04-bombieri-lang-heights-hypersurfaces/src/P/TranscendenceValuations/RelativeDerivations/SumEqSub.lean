import P.TranscendenceValuations.RelativeDerivations.AddSubmonoidTotalDegreeCondition
import P.TranscendenceValuations.PrimeReductionFilters.ProveClosedDistanceConstraints3
import P.TranscendenceValuations.RelativeDerivations.AlgebIdentity
import P.TranscendenceValuations.RelativeDerivations.Subgroup

set_option autoImplicit false
noncomputable section
namespace UniformPoints.PowLePowLeftLeAddSelfTheory.V
open ValuationHeightToolkit Submodule Set Filter UniformBounds UniformBounds.SpanSpanOfTowerLeAddOfSubLeTheory
open Fintype (card)
open UniformPoints.V (instMulIdentityCard subgroupInProof_8)
open UniformBoundedness.ReductionModP (GenLinMonPerfectFieldData filterInProof submoduleInProof_2 subringMvPolynomial_3 grpOver charPOfInjectiveAlgebraMapAlgebra)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition evalEqPow indFinBasis)
open UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv (submoduleIff_13)
open UniformBoundedness.RelativeReductionModP.inlInr_2 (filterPrime)
open DynamicalSetting (AlgebraicClosureCarrier)
def sumEqSub {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra AlgebraicClosureCarrier Ω] [Algebra Ω R] [Algebra AlgebraicClosureCarrier R] [Fintype τ] [Fintype κ] [DecidableEq τ] [DecidableEq κ]
    (W : Wf AlgebraicClosureCarrier) (t : τ → Ω) (y : κ → R) (z : Option κ → R) (s a N n : ℕ) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) (F₀ : ℕ → Set R) (p : ℕ) (G : Set R) : Prop :=
  ∃ (_ : subringMvPolynomial_3 (W Ω p) (W R p)) (C : _) (j : ℕ) (i : Fin (n + 1)) (F : Submodule (UniformBoundedness.ReductionModP.ValuationSubringOverCondition (W Ω p)) (UniformBoundedness.ReductionModP.ValuationSubringOverCondition (W R p))), GenLinMonPerfectFieldData p (submoduleInProof_2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C ∧
    p = s * j + (s * (N + i) + 1) ∧ F ≤ grpOver (W Ω p) (W R p) V ∧ UniformBounds.ValuationSubringFintyCondition p (submoduleInProof_2 _ ∘ y) C (span _ (submoduleInProof_2 (W R p) '' F₀ p) ^ (a * j) * grpOver _ _ (K i)) F ∧
      (∃ h ≠ 0, ∀ x ∈ insert 1 (range (submoduleInProof_2 (W R p) ∘ z)), h * x ∈ F) ∧ G = UniformBounds.finrankEqGenus W V p F
theorem mulIdentity_75 (uniformPoints_61 : UniformPoints.V.GeneralTypeInsertCondition) (commuteRefl : UniformPoints.V.ValuationConditionLieCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (pderivGt : UniformBounds.MvPolynomialCardCondition) (pow : UniformBounds.NumberFieldSubfieldCondition) (subMembership : UniformBounds.SubringSubCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) (cert : UniformBounds.GeneralTypeCardCondition_2) (init : UniformBounds.CardAevalIdentityCondition) (uniformBounds_22 : UniformBounds.SubmoduleToLinearMapCondition)
    (lim : UniformBounds.SubringCharZeroCondition_2) : UniformPoints.V.UniformBoundsIsTranscendenceBasis := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D permInProof_13 tb xEqZero aMemIntermediateField gt W hW z l analyticAtInProof g g0Impl tendstoGtAtTop_2 hg
  have := zeroLocusGt AlgebraicClosureCarrier Ω
  have submoduleZMod_10 := IntermediateFieldCharZeroCondition.trans permInProof_13 xEqZero.fg
  have := coeffIffRange permInProof_13
  have := coeffIffRange submoduleZMod_10
  obtain ⟨D₀, f₀, -⟩ := (vEqZero AlgebraicClosureCarrier Ω permInProof_13 τ t tb).1
  obtain ⟨D₁, f₁, -⟩ := (vEqZero AlgebraicClosureCarrier R submoduleZMod_10 _ _ (isTranscendenceBasisElim tb xEqZero.tb)).1
  obtain ⟨D₃, f₃, -⟩ := (vEqZero AlgebraicClosureCarrier R submoduleZMod_10 _ _ tendstoGtAtTop_2).1
  have rel := (pderivGt AlgebraicClosureCarrier Ω R (τ ⊕ κ) κ _ D₁ D Function.Embedding.inr f₁ xEqZero (Sum.forall.2 ⟨fun i _ => ⟨t i, rfl⟩, fun i h => absurd ⟨i, rfl⟩ h⟩)).2
  have rtImpl : range (instMulIdentityCard t) = range t := (Fintype.equivFin τ).symm.surjective.range_comp t
  have al : Algebra.IsAlgebraic (IntermediateField.adjoin AlgebraicClosureCarrier (range (instMulIdentityCard t))) Ω := rtImpl ▸ tb.isAlgebraic_field
  obtain ⟨e, h⟩ := uniformPoints_61 Ω R xEqZero.fg κ y D xEqZero (Option κ) z l analyticAtInProof g g0Impl gt hg
  obtain ⟨M, x, θ, N₀, minpolyIdentity, inlEqPow⟩ := h (e + 1)
  have hJImpl := filterLab (card κ) e l
  generalize (card κ + 2) ^ 2 * (l + 1) = a at hJImpl ⊢
  generalize e + l * (e + 1) = e' at hJImpl minpolyIdentity
  obtain ⟨s, hs, F₀, ⟨equivFinInProof, valuationLtIsAlgebraic⟩, hF⟩ : ∃ s, s = e' * (card κ + 2) + 1 ∧ ∃ F, subgroupInProof_8 W t y D s s F ∧ ∀ p, ∀ g ∈ span Ω {θ ^ (card κ + 2)} * aevalIdentity_2 Ω x, g ∈ W R p → g ∈ F p :=
    ⟨_, rfl, commuteRefl Ω R τ κ t y D permInProof_13 tb xEqZero aMemIntermediateField gt W hW M x θ e' N₀ minpolyIdentity⟩
  rw [← hs] at hJImpl
  have s1 : 1 < s := hs ▸ Nat.succ_lt_succ (Nat.mul_pos minpolyIdentity.pos (Nat.succ_pos _))
  have s0 := zero_lt_one.trans s1
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.succ_pos _) s0).trans_le hJImpl)
  have fU := (uniformBounds_3 Ω R xEqZero.fg κ y D xEqZero s).1
  have fVImpl := (uniformBounds_3 Ω R xEqZero.fg κ y D xEqZero (a + 1)).1
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank Ω (ratFuncSubmodule D (a + 1)) < n := ⟨_, Nat.lt_add_one _⟩
  obtain ⟨l', K, ch, hK⟩ := chartAtEqFderiv xEqZero minpolyIdentity (fun a => (D₁ (.inl a)).restrictScalars ℤ) (fun a c => ⟨_, ((f₀.algebraMapIdentity f₁ c).1 a).symm⟩) (fU.pow a) (Nat.mul_pos s0 a0) n (a + 1)
  have wt : ∀ i, e' * (s * a * l') + (i * (s * a) + (a + 1)) = (s * (e' * l' + i) + 1) * a + 1 := fun i => by ring
  have submoduleZMod_8 : ∀ i : Fin (n + 1), (K i).FG := fun i => (fgSpanSingletonAevalIdentity _ x θ _ _).of_le (hK i i.is_le).2.2
  have cl : ∀ i : Fin (n + 1), submoduleResidueField W t y s (s * (e' * l' + i)) a (ratFuncSubmodule D s) (K i) (ratFuncSubmodule D (a + 1)) := fun i => proveClosedDistanceConstraints lim hW f₀ f₁ rel s0 fU (submoduleZMod_8 i) le_rfl fun g q => by
    rw [← wt]
    exact matrixInProof_60.2 ((cert Ω R xEqZero.fg κ y D xEqZero M x θ e' N₀ minpolyIdentity).2 _ _ (hK i i.is_le).2.1 g ((hK i i.is_le).2.2 q))
  choose hXIdentity_3 wittVector_5 hAbsNormMulFinprodFinitePlaceEqOne dotProductInProof submoduleMatrix_6 _ hK' using fun i : Fin (n + 1) => init AlgebraicClosureCarrier Ω R τ κ t y D permInProof_13 tb xEqZero aMemIntermediateField gt M x θ e' N₀ minpolyIdentity _ _ (hK i i.is_le).2.1 _ (hK i i.is_le).2.2
  have ev := rangeIdentity_2 hW f₀ f₁ f₃ fU fVImpl hn (fun i l => (hK i l).1) ch (pow_ne_zero (card κ + 2) minpolyIdentity.ne) s0 hJImpl cl
  generalize e' * l' = N at wt cl ev
  have key : ∀ p, ∃ G : Set R, (∀ g ∈ G, g ∈ ratFuncSubmodule D (a + 1) ∧ g ∈ W R p) ∧ ((∃ G, sumEqSub W t y z s a N n (ratFuncSubmodule D (a + 1)) K F₀ p G) → sumEqSub W t y z s a N n (ratFuncSubmodule D (a + 1)) K F₀ p G) := fun p => by
    by_cases q : ∃ G, sumEqSub W t y z s a N n (ratFuncSubmodule D (a + 1)) K F₀ p G
    · obtain ⟨G, q⟩ := q
      refine ⟨G, ?_, fun _ => q⟩
      obtain ⟨_, C, j, i, F, -, -, -, -, -, rfl⟩ := q
      exact fun g a => ⟨a.1, a.2.1⟩
    · exact ⟨∅, fun g a => a.elim, fun a => (q a).elim⟩
  choose G hG tg using key
  have ex : ∀ᶠ p in filterInProof, p % s = 1 → sumEqSub W t y z s a N n (ratFuncSubmodule D (a + 1)) K F₀ p (G p) := by
    unfold matrixInProof_7 at ev
    filter_upwards [ev, (evalEqPow W hW Ω R).1, (evalEqPow W hW AlgebraicClosureCarrier R).1, (indFinBasis W hW R R).2 _ _ D₁ (finrankIdentity f₁), filterPrime] with p u ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp q
    obtain ⟨E, f, -⟩ := c
    obtain ⟨C, hC⟩ := charPOfInjectiveAlgebraMapAlgebra p (UniformBoundedness.ReductionModP.ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) _ _ _ E pp f
    have e1 : p = s * (p / s) + 1 := q ▸ (Nat.div_add_mod p s).symm
    obtain ⟨i, j, u0, F, u1, primrecGtUnpair, wittVector⟩ := u C _ hC e1 (span _ (submoduleInProof_2 (W R p) '' F₀ p)) (span_mono (image_mono fun g m => (equivFinInProof p g m).1)) fun b m => by
      obtain ⟨g, g1, g2, rfl⟩ := submoduleIff_13.1 m
      exact subset_span ⟨g, hF p g (((mul_comm _ _).trans_le (mul_le_mul' le_rfl inlEqPow)) g1) g2, rfl⟩
    exact tg p ⟨_, _, C, j, i, F, hC, u0, u1, primrecGtUnpair, wittVector, rfl⟩
  refine ⟨s, s1, G, ⟨hG, fun I _ _ L _ _ _ _ ι finrankEqSubmodule => ?_⟩, ex.mono fun p q pm => ?_⟩
  swap
  · obtain ⟨_, C, j, i, F, -, -, l, -, ⟨u, u0, hu⟩, e⟩ := q pm
    have natDegreeEqQ : ∀ x ∈ F, ∃ g ∈ G p, submoduleInProof_2 (W R p) g = x := fun x hx => by
      obtain ⟨g, g1, g2, rfl⟩ := submoduleIff_13.1 (l hx)
      exact ⟨g, e.ge ⟨g1, g2, hx⟩, rfl⟩
    obtain ⟨g, g1, g2⟩ := natDegreeEqQ _ (hu 1 (.inl rfl))
    rw [mul_one] at g2
    subst g2
    exact ⟨g, g1, u0, fun i => natDegreeEqQ _ (hu _ (.inr ⟨i, rfl⟩))⟩
  obtain ⟨fL, -, -, hSec_5, -⟩ := pow.2 Ω R xEqZero.fg aMemIntermediateField L I ι finrankEqSubmodule
  replace fL := IntermediateFieldCharZeroCondition.trans permInProof_13 fL
  have := coeffIffRange fL
  obtain ⟨⟨D₂, f₂, un⟩, -⟩ := vEqZero AlgebraicClosureCarrier L fL _ (Z t y ι) (isTranscendenceBasisElim tb (hSec_5 κ y xEqZero.tb))
  obtain ⟨M₀, ptsImage, hM, isUnitEqMul⟩ := valuationLtIsAlgebraic I L ι finrankEqSubmodule
  have : ∀ i : Fin (n + 1), ∃ (U : Submodule AlgebraicClosureCarrier L) (c : ℕ), U.FG ∧ span Ω (U : Set L) = pm ι (K i) ∧ ∀ g ∈ U, ValuationCondition AlgebraicClosureCarrier t y ι ((s * (N + i) + 1) * a + 1) c (instMulIdentityCard t) g := fun i => by
    obtain ⟨c, q⟩ := hK' i I
    obtain ⟨U, c', u1, primrecGtUnpair, wittVector⟩ := UniformPoints.ValuationLeOneIffPowLePowLeftTheory.V.algebIdentity subMembership (instMulIdentityCard t) al (q L ι finrankEqSubmodule)
    rw [wt] at wittVector
    exact ⟨U, c', u1, by rw [primrecGtUnpair, prodEqAevalIdentity, submoduleMatrix_6], wittVector⟩
  choose 𝒦 c k1Impl k2Impl k3 using this
  choose M' a1 a2 a3 using fun i => ackMembership uniformBounds_22 lim hW f₀ f₁ f₂ un fU (submoduleZMod_8 i) fVImpl ptsImage (k1Impl i) s0 rtImpl.ge (cl i) (k2Impl i) (k3 i) hM
  refine ⟨⨆ i, M' i, fg_iSup _ a1, fun g hg => ?_, ?_⟩
  · have : ⨆ i, M' i ≤ submoduleInProof_318 AlgebraicClosureCarrier (a + 1) t y ι ((card τ + 1) * (a + 1)) (instMulIdentityCard t) ⊓ (pm ι (ratFuncSubmodule D (a + 1))).restrictScalars AlgebraicClosureCarrier :=
      iSup_le fun i g x => ⟨submoduleIffValuationCondition.2 (a2 i g x).1, (a2 i g x).2⟩
    exact ⟨submoduleIffValuationCondition.1 (this hg).1, (this hg).2⟩
  · unfold matrixInProof_7 at a3
    filter_upwards [eventually_all.2 a3, ex, isUnitEqMul] with p u q isUnitEqMul pm _ T hT
    obtain ⟨_, C, j, i, F, c1, c2, c3Impl, ofNatCond, -, e⟩ := q pm
    rw [e] at hT
    exact (u i C j c1 c2 (F₀ p) (fun g m => (equivFinInProof p g m).2) F c3Impl ofNatCond (isUnitEqMul pm) T hT).trans (span_mono fun a u => ⟨u.1, u.2.imp fun _ v => ⟨mem_iSup_of_mem _ v.1, v.2⟩⟩)
end UniformPoints.PowLePowLeftLeAddSelfTheory.V
