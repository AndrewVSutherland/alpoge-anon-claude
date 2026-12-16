import P.TranscendenceValuations.ResidueMaps.SubmoduleConditionUniformBounds
import P.TranscendenceValuations.ResidueMaps.TransitionMap
import P.TranscendenceValuations.ReductionModPrimes.Fin

set_option autoImplicit false
noncomputable section
namespace UniformBounds.SpanSpanOfTowerLeAddOfSubLeTheory
open Submodule Set Filter
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver matrixInProof_20 charPOfInjectiveAlgebraMapAlgebra)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition evalEqPow indFinBasis)
open UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv (submoduleIff_13 submoduleIdentity_14)
open UniformBoundedness.RelativeReductionModP.inlInr_2 (algebraMapEqSubmodule surjectiveSubmodule grpOverIdentity_7 filterPrime prodMembership submoduleEqW)
open DynamicalSetting (AlgebraicClosureCarrier)
theorem coeffIffRange {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] (h : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier K) : subringPadicAlgCl AlgebraicClosureCarrier K :=
  { zeroLocusGt AlgebraicClosureCarrier K with
    fg := h
    reg := fun a p => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem finrankIdentity {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : subringInProof_4 z D) : frameInProof z D :=
  ⟨h.dual, h.tb.1, h.fin, h.totalDegreeEqAeval_2⟩
theorem vanishingIdealIff {S : Type} [CommSemiring S] (M B K : S) (m q A j : ℕ) : (M ^ (m + 1) * B ^ (q * (m + 2))) ^ j * (M ^ (1 + A * m) * K * B ^ (q * (m + 2) * A)) =
    B ^ (q * ((m + 2) * (j + A))) * (M ^ ((m + 1) * j + (1 + A * m)) * K) := by ring
section
variable {k Ω R L I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L)
abbrev pm (F : Submodule Ω R) : Submodule Ω L := ∏ i, F.map (ι i).toLinearMap
theorem powIdentity_93 (F K : Submodule Ω R) (n : ℕ) : pm ι (F ^ n * K) = pm ι F ^ n * pm ι K := by
  simp only [pm, Submodule.map_mul, Submodule.map_pow, Finset.prod_mul_distrib, Finset.prod_pow]
theorem prodIdentity_105 (F : Submodule Ω R) : pm ι F = span Ω {a | ∃ f : I → R, (∀ i, f i ∈ F) ∧ a = ∏ i, ι i (f i)} := by
  have : pm ι F = ∏ i, span Ω (ι i '' F) := Finset.prod_congr rfl fun i _ => (span_eq (F.map (ι i).toLinearMap)).symm
  rw [this, Submodule.prod_span]
  congr 1
  ext a
  rw [Set.mem_fintype_prod]
  refine ⟨fun ⟨f, p, e⟩ => ?_, fun ⟨f, p, e⟩ => ⟨_, fun i => ⟨_, p i, rfl⟩, e.symm⟩⟩
  choose c q r using p
  exact ⟨c, q, e.symm.trans (Finset.prod_congr rfl fun i _ => (r i).symm)⟩
variable [Algebra k Ω] [Algebra k L] [IsScalarTower k Ω L]
variable (k Ω L) in
def ex : Submodule k L →* Submodule Ω L where
  toFun A := span Ω A
  map_one' := by
    show span Ω ((1 : Submodule k L) : Set L) = 1
    rw [one_eq_span (R := k), span_span_of_tower, one_eq_span]
  map_mul' A B := by
    show span Ω ((A * B : Submodule k L) : Set L) = span Ω A * span Ω B
    rw [mul_eq_span_mul_set A B, span_span_of_tower, span_mul_span]
variable (Ω) in
theorem spanIdentity_64 (M K : Submodule k L) (n : ℕ) : span Ω ((M ^ n * K : Submodule k L) : Set L) = span Ω (M : Set L) ^ n * span Ω (K : Set L) :=
  ((ex k Ω L).map_mul _ _).trans (congrArg (· * ex k Ω L K) ((ex k Ω L).map_pow _ _))
theorem sMemEval {τ : Type} (t : τ → Ω) {M 𝒦 : Submodule k L} {V K : Submodule Ω R} (hM : span Ω (M : Set L) ≤ pm ι V) (hK : span Ω (𝒦 : Set L) = pm ι K) {e n : ℕ} {g : L}
    (h : g ∈ span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ e * (M ^ n * 𝒦)) : g ∈ pm ι (V ^ n * K) := by
  have a : g ∈ span Ω _ := subset_span h
  have b : span Ω (insert 1 (range (algebraMap Ω L ∘ t))) ≤ 1 := span_le.2 (by
    rintro _ (rfl | ⟨a, rfl⟩)
    exacts [Submodule.one_le.1 le_rfl, Submodule.algebraMap_mem _])
  have c := mul_le_mul' (pow_le_pow_left' b e) (mul_le_mul' (pow_le_pow_left' hM n) hK.le)
  rw [one_pow, one_mul, ← powIdentity_93] at c
  refine c ?_
  have d := (spanIdentity_64 Ω _ _ e).le a
  rwa [span_span_of_tower, spanIdentity_64] at d
variable {A : ValuationSubring k} {B : ValuationSubring Ω} {S : ValuationSubring R} {T : ValuationSubring L}
variable (A B T) in
theorem mapDomainEqDegree [subringMvPolynomial_3 A B] [subringMvPolynomial_3 B T] [subringMvPolynomial_3 A T] : IsScalarTower (ValuationSubringOverCondition A) (ValuationSubringOverCondition B) (ValuationSubringOverCondition T) := .of_algebraMap_eq fun c => by
  obtain ⟨c, rfl⟩ := surjectiveSubmodule _ c
  rw [algebraMapEqSubmodule, algebraMapEqSubmodule, algebraMapEqSubmodule, ← IsScalarTower.algebraMap_apply]
theorem toLinearMapIdentity [subringMvPolynomial_3 B S] [subringMvPolynomial_3 B T] {j : R →ₐ[Ω] L} {j' : ValuationSubringOverCondition S →ₐ[ValuationSubringOverCondition B] ValuationSubringOverCondition T} (h : ∀ g, j' (submoduleInProof_2 _ g) = submoduleInProof_2 _ (j g)) (E : Submodule Ω R) :
    (grpOver B S E).map j'.toLinearMap = grpOver B T (E.map j.toLinearMap) := by
  rw [grpOver, grpOver, Submodule.map_span, Submodule.map_coe, image_image, image_image]
  exact congrArg _ (image_congr fun g _ => h g)
end
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra AlgebraicClosureCarrier Ω] [Algebra Ω R] [Algebra AlgebraicClosureCarrier R] [Algebra Ω L] [Algebra AlgebraicClosureCarrier L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] {W : Wf AlgebraicClosureCarrier} {ι : I → R →ₐ[Ω] L}
theorem submoduleIdentity_54 {p : ℕ} [subringMvPolynomial_3 (W Ω p) (W R p)] [subringMvPolynomial_3 (W Ω p) (W L p)] {ι' : I → ValuationSubringOverCondition (W R p) →ₐ[ValuationSubringOverCondition (W Ω p)] ValuationSubringOverCondition (W L p)} (h : ∀ i g, ι' i (submoduleInProof_2 _ g) = submoduleInProof_2 _ (ι i g))
    (h' : ∀ i, ∀ g ∈ W R p, ι i g ∈ W L p) {V : Submodule Ω R} {F : Submodule (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p))} (l : F ≤ grpOver _ _ V) :
    span (ValuationSubringOverCondition (W Ω p)) {a | ∃ g : I → R, (∀ i, g i ∈ finrankEqGenus W V p F) ∧ a = submoduleInProof_2 (W L p) (∏ i, ι i (g i))} = pm ι' F := by
  rw [prodIdentity_105]
  congr 1
  ext a
  refine ⟨fun ⟨g, q, e⟩ => ⟨fun i => submoduleInProof_2 _ (g i), fun i => (q i).2.2, ?_⟩, fun ⟨f, q, e⟩ => ?_⟩
  · rw [e, submoduleIdentity_14 _ fun i => h' i _ (q i).2.1]
    exact Finset.prod_congr rfl fun i _ => (h i _).symm
  · choose g a1 a2 a3 using fun i => submoduleIff_13.1 (l (q i))
    refine ⟨g, fun i => ⟨a1 i, a2 i, show submoduleInProof_2 _ (g i) ∈ F by rw [a3]; exact q i⟩, ?_⟩
    rw [e, submoduleIdentity_14 _ fun i => h' i _ (a2 i)]
    exact Finset.prod_congr rfl fun i _ => by rw [← h, a3]
variable [IsScalarTower AlgebraicClosureCarrier Ω R] [IsScalarTower AlgebraicClosureCarrier Ω L] [subringPadicAlgCl AlgebraicClosureCarrier Ω] [subringPadicAlgCl AlgebraicClosureCarrier R] [subringPadicAlgCl AlgebraicClosureCarrier L]
variable (Ω R L) in
theorem filterInProof_19 (hW : KillingFormToSubmoduleCondition W) : ∀ᶠ p in filterInProof, Nonempty (subringMvPolynomial_3 (W AlgebraicClosureCarrier p) (W Ω p)) ∧ Nonempty (subringMvPolynomial_3 (W AlgebraicClosureCarrier p) (W R p)) ∧ Nonempty (subringMvPolynomial_3 (W AlgebraicClosureCarrier p) (W L p)) ∧
    Nonempty (subringMvPolynomial_3 (W Ω p) (W R p)) ∧ Nonempty (subringMvPolynomial_3 (W Ω p) (W L p)) := by
  filter_upwards [(evalEqPow W hW AlgebraicClosureCarrier Ω).1, (evalEqPow W hW AlgebraicClosureCarrier R).1, (evalEqPow W hW AlgebraicClosureCarrier L).1, (evalEqPow W hW Ω R).1, (evalEqPow W hW Ω L).1] with p a b c d e using ⟨a.1, b.1, c.1, d.1, e.1⟩
variable (ι) in
theorem hom (hW : KillingFormToSubmoduleCondition W) : ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W Ω p) (W R p)] [subringMvPolynomial_3 (W Ω p) (W L p)], ∃ ι' : I → ValuationSubringOverCondition (W R p) →ₐ[ValuationSubringOverCondition (W Ω p)] ValuationSubringOverCondition (W L p),
    (∀ i g, ι' i (submoduleInProof_2 _ g) = submoduleInProof_2 _ (ι i g)) ∧ ∀ i, ∀ g ∈ W R p, ι i g ∈ W L p := by
  have hι : ∀ i, ∀ᶠ p in filterInProof, ∃ β, matrixInProof_20 (W R p) (W L p) (ι i : R →+* L) β := fun i => by
    letI := (ι i : R →+* L).toAlgebra
    have : IsScalarTower AlgebraicClosureCarrier R L := .of_algebraMap_eq fun c => (((ι i).restrictScalars AlgebraicClosureCarrier).commutes c).symm
    exact (evalEqPow W hW R L).1.mono fun p h => h.1.elim fun o => ⟨o.β, o.boundedDegreeRename_2⟩
  filter_upwards [eventually_all.2 hι] with p hβ _ _
  choose β hβ using hβ
  exact ⟨fun i => ⟨β i, fun c => by
    obtain ⟨c, rfl⟩ := surjectiveSubmodule _ c
    rw [algebraMapEqSubmodule, algebraMapEqSubmodule]
    exact ((hβ i).2 _).trans (congrArg _ ((ι i).commutes c))⟩, fun i => (hβ i).2, fun i g m => ValuationSubring.mem_comap.1 ((hβ i).1.ge m)⟩
theorem grpOverIdentity_14 (hW : KillingFormToSubmoduleCondition W) {U : Submodule AlgebraicClosureCarrier L} (f : U.FG) (j : ℕ) : ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W AlgebraicClosureCarrier p) (W L p)], grpOver (W AlgebraicClosureCarrier p) (W L p) (U ^ j) = grpOver _ _ U ^ j := by
  filter_upwards [grpOverIdentity_7 evalEqPow hW (Finset.range j) fun _ => f] with p a _
  have := a
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range] at this
variable (Ω) in
theorem spanEqGrpOver (hW : KillingFormToSubmoduleCondition W) {U : Submodule AlgebraicClosureCarrier L} (f : U.FG) : ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W AlgebraicClosureCarrier p) (W Ω p)] [subringMvPolynomial_3 (W AlgebraicClosureCarrier p) (W L p)] [subringMvPolynomial_3 (W Ω p) (W L p)],
    span (ValuationSubringOverCondition (W Ω p)) (grpOver (W AlgebraicClosureCarrier p) (W L p) U : Set (ValuationSubringOverCondition (W L p))) = grpOver _ _ (span Ω (U : Set L)) := by
  obtain ⟨s, rfl⟩ := f
  filter_upwards [(evalEqPow W hW AlgebraicClosureCarrier L).2.2.1 s s.finite_toSet, (evalEqPow W hW Ω L).2.2.1 s s.finite_toSet] with p a b _ _ _
  have := mapDomainEqDegree (W AlgebraicClosureCarrier p) (W Ω p) (W L p)
  rw [a.1, span_span_of_tower, span_span_of_tower, b.1]
variable (ι) in
theorem grpOverIdentity_12 (hW : KillingFormToSubmoduleCondition W) {V : Submodule Ω R} (f : V.FG) : ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W Ω p) (W R p)] [subringMvPolynomial_3 (W Ω p) (W L p)] (ι' : I → ValuationSubringOverCondition (W R p) →ₐ[ValuationSubringOverCondition (W Ω p)] ValuationSubringOverCondition (W L p)),
    (∀ i g, ι' i (submoduleInProof_2 _ g) = submoduleInProof_2 _ (ι i g)) → grpOver (W Ω p) (W L p) (pm ι V) = pm ι' (grpOver _ _ V) := by
  filter_upwards [grpOverIdentity_7 evalEqPow hW Finset.univ fun i => f.map (ι i).toLinearMap] with p a _ _ ι' h
  exact Eq.trans a (Finset.prod_congr rfl fun i _ => (toLinearMapIdentity (h i) V).symm)
theorem aevalIff_3 [DecidableEq I] (uniformBounds_22 : SubmoduleToLinearMapCondition) (hW : KillingFormToSubmoduleCondition W) {t : τ → Ω} {y : κ → R} {D₀ D₁ D₂} (f₀ : subringInProof_4 (k := AlgebraicClosureCarrier) t D₀) (f₁ : subringInProof_4 (k := AlgebraicClosureCarrier) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : subringInProof_4 (k := AlgebraicClosureCarrier) (Z t y ι) D₂) : ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W AlgebraicClosureCarrier p) (W Ω p)] [subringMvPolynomial_3 (W AlgebraicClosureCarrier p) (W R p)] [subringMvPolynomial_3 (W AlgebraicClosureCarrier p) (W L p)] [subringMvPolynomial_3 (W Ω p) (W R p)] [subringMvPolynomial_3 (W Ω p) (W L p)],
    (∃ C, GenLinMonPerfectFieldData p (submoduleInProof_2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C) ∧ (∃ C', GenLinMonPerfectFieldData p (submoduleInProof_2 (W L p) ∘ Z t y ι) C') ∧ ∀ (ι' : I → ValuationSubringOverCondition (W R p) →ₐ[ValuationSubringOverCondition (W Ω p)] ValuationSubringOverCondition (W L p)),
      (∀ i g, ι' i (submoduleInProof_2 _ g) = submoduleInProof_2 _ (ι i g)) → ∀ C C', GenLinMonPerfectFieldData p (submoduleInProof_2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → GenLinMonPerfectFieldData p (submoduleInProof_2 (W L p) ∘ Z t y ι) C' →
        ∀ Θ F : Submodule (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)), (∀ g ∈ Θ, C g ∈ F) → (∀ g ∈ pm ι' Θ, C' g ∈ pm ι' F) ∧ ∀ G : Submodule (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) (ValuationSubringOverCondition (W L p)),
          TotalDegreeCondition_2 p (submoduleInProof_2 _ ∘ y) C Θ F → span (ValuationSubringOverCondition (W Ω p)) (G : Set (ValuationSubringOverCondition (W L p))) = pm ι' Θ → span (ValuationSubringOverCondition (W Ω p)) (C' '' (span (ValuationSubringOverCondition (W AlgebraicClosureCarrier p))
            (insert 1 (range (algebraMap (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W L p)) ∘ submoduleInProof_2 _ ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :)) = pm ι' F := by
  filter_upwards [(indFinBasis W hW Ω Ω).2 _ _ D₀ (finrankIdentity f₀), (indFinBasis W hW R R).2 _ _ D₁ (finrankIdentity f₁), (indFinBasis W hW L L).2 _ _ D₂ (finrankIdentity f₂), (evalEqPow W hW AlgebraicClosureCarrier L).1, filterPrime] with p a b c o pp _ _ _ _ _
  obtain ⟨-, _, _⟩ := o
  obtain ⟨E₀, g₀, -⟩ := a
  obtain ⟨E₁, g₁, -⟩ := b
  obtain ⟨E₂, g₂, -⟩ := c
  refine ⟨charPOfInjectiveAlgebraMapAlgebra p (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) _ _ _ E₁ pp g₁, charPOfInjectiveAlgebraMapAlgebra p (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) _ _ _ E₂ pp g₂, fun ι' h C C' hC hC' Θ F cl => ?_⟩
  have e1 : submoduleInProof_2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)) ∘ submoduleInProof_2 _ ∘ t) (submoduleInProof_2 _ ∘ y) := funext fun i => by
    rcases i with i | i
    exacts [(algebraMapEqSubmodule _ _).symm, rfl]
  have e2 : submoduleInProof_2 (W L p) ∘ Z t y ι = Z (submoduleInProof_2 _ ∘ t) (submoduleInProof_2 _ ∘ y) ι' := funext fun i => by
    rcases i with i | i
    exacts [(algebraMapEqSubmodule _ _).symm, (h _ _).symm]
  have := mapDomainEqDegree (W AlgebraicClosureCarrier p) (W Ω p) (W R p)
  have := mapDomainEqDegree (W AlgebraicClosureCarrier p) (W Ω p) (W L p)
  rw [e1] at g₁ hC
  rw [e2] at hC'
  exact uniformBounds_22 p (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)) τ κ (submoduleInProof_2 _ ∘ t) (submoduleInProof_2 _ ∘ y) E₀ E₁ C pp g₀ g₁ hC Θ F cl (ValuationSubringOverCondition (W L p)) I ι' C' hC'
end
end UniformBounds.SpanSpanOfTowerLeAddOfSubLeTheory
