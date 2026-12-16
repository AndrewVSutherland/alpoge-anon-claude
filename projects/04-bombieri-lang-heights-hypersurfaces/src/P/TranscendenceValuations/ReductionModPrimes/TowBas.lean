import P.TranscendenceValuations.ResidueMaps.IndFinBasis
set_option autoImplicit false

namespace UniformBoundedness.RelativeReductionModP.FgDefMulInvCancelRightTheory
open UniformBoundedness.ReductionModP hiding subringPadicAlgCl Wf KillingFormToSubmoduleCondition CharZeroCardCondition ProCondition ProConditionCharPCondition ProConditionFiniteDimensional FullCondition_2 ValuationCondition Dv SubmoduleCharZeroCondition UniformBoundsGeneralPosition FiniteDimensionalFinrankCondition_2 SubringContainsSpecialLinear FrameValuationCondition FullCondition_3 FullConditionCharZeroCondition ValuationCondition_8
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter Submodule
noncomputable section
section
variable {K L : Type} [Field K] [Field L] (α : K →+* L)
theorem addIdentity_616 (a b : L) : letIToAlgebra α (a + b) = letIToAlgebra α a + letIToAlgebra α b := by
  letI := α.toAlgebra
  exact (Algebra.trace K L).map_add a b
theorem mulIdentity_157 (c : K) (a : L) : letIToAlgebra α (α c * a) = c * letIToAlgebra α a := by
  letI := α.toAlgebra
  exact (congrArg (Algebra.trace K L) (Algebra.smul_def c a).symm).trans ((Algebra.trace K L).map_smul c a)
theorem matrixEqSubmodule_3 {W : Wf 𝕜} (r : KillingFormToSubmoduleCondition W) [Algebra 𝕜 K] [subringPadicAlgCl 𝕜 K] [Algebra 𝕜 L] [subringPadicAlgCl 𝕜 L]
    (c : ∀ q, α (algebraMap 𝕜 K q) = algebraMap 𝕜 L q) {g : L} (h : letIToAlgebra α g ≠ 0) : ∀ᶠ p in filterInProof, ∃ β, matrixInProof_20 (W K p) (W L p) α β ∧
    ∀ a ∈ W L p, letIToAlgebra α a ∈ W K p ∧ letIToAlgebra β (submoduleInProof_2 _ a) = submoduleInProof_2 _ (letIToAlgebra α a) := by
  letI := α.toAlgebra
  haveI : IsScalarTower 𝕜 K L := .of_algebraMap_eq fun q => (c q).symm
  have fd : FiniteDimensional K L := by
    by_contra n
    exact h (LinearMap.congr_fun (Algebra.trace_eq_zero_of_not_exists_basis K fun ⟨_, ⟨b⟩⟩ => n (Module.Finite.of_basis b)) g)
  filter_upwards [(indFinBasis W r K L).1 fd, r.map K L ⟨α, c⟩] with p h1 h2
  obtain ⟨β, e⟩ := existsMatrix_5 α h2
  exact ⟨β, e, (@h1 ⟨β, e⟩).2⟩
end

variable (W : Wf 𝕜) {ν : matrixInProof_2} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra 𝕜 Ω] [Algebra 𝕜 Y] [Algebra 𝕜 R]
  [Algebra Ω R] [Algebra Y R] (S : mvPowerSeries_3 ν Ω Y R)
structure mvPowerSeries (p : ℕ) [subringMvPolynomial_3 (W Ω p) (W R p)] (S' : mvPowerSeries_3 ν (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W Y p)) (ValuationSubringOverCondition (W R p))) : Prop where
  y : S'.y = submoduleInProof_2 _ ∘ S.y
  x : S'.x = submoduleInProof_2 _ ∘ S.x
  φ : ∀ a, S'.φ (submoduleInProof_2 _ a) = submoduleInProof_2 _ (S.φ a)
  lam : S'.lam = submoduleInProof_2 _ S.lam ∧ submoduleInProof_2 (W R p) S.lam ≠ 0
  τ : ∀ g ∈ W R p, S'.τ (submoduleInProof_2 _ g) = submoduleInProof_2 _ (S.τ g)
variable (ν Ω Y R) in
abbrev subringInProof_4 := ∀ (p : ℕ) [subringMvPolynomial_3 (W Ω p) (W R p)] [subringMvPolynomial_3 (W Y p) (W R p)], mvPowerSeries_3 ν (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W Y p)) (ValuationSubringOverCondition (W R p)) →
  Submodule (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p))
def G (U : Submodule Ω R) (f : subringInProof_4 W ν Ω Y R) : Prop :=
  U.FG ∧ ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W Ω p) (W R p)] [subringMvPolynomial_3 (W Y p) (W R p)] S', mvPowerSeries W S p S' → f p S' = grpOver _ _ U
variable {W S} {U U' : Submodule Ω R} {f f' : subringInProof_4 W ν Ω Y R}
theorem G.le (h : G W S U f) (h' : G W S U' f') (l : U ≤ U') :
    ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W Ω p) (W R p)] [subringMvPolynomial_3 (W Y p) (W R p)] S', mvPowerSeries W S p S' → f p S' ≤ f' p S' := by
  filter_upwards [h.2, h'.2] with p a b _ _ S' d
  rw [a S' d, b S' d]; exact grpOverBound_4 l
variable [subringPadicAlgCl 𝕜 Ω] [subringPadicAlgCl 𝕜 R] [IsScalarTower 𝕜 Ω R] (evalEqPow : ProConditionCharPCondition 𝕜) (r : KillingFormToSubmoduleCondition W)
include evalEqPow r
theorem spanInProof_10 {s : Set R} (n : s.Finite)
    (h : ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W Ω p) (W R p)] [subringMvPolynomial_3 (W Y p) (W R p)] S', mvPowerSeries W S p S' → f p S' = span _ (submoduleInProof_2 _ '' s)) : G W S (span Ω s) f := by
  refine ⟨fg_span n, ?_⟩
  filter_upwards [h, (evalEqPow W r Ω R).2.2.1 s n] with p a b _ _ S' d
  rw [a S' d, b.1]
theorem aevalIdentityIdentity_49 (h : G W S U f) (h' : G W S U' f') : G W S (U * U') fun p _ _ S' => f p S' * f' p S' := by
  refine ⟨h.1.mul h'.1, ?_⟩
  filter_upwards [h.2, h'.2, ((evalEqPow W r Ω R).2.2.2 U U' h.1 h'.1).1] with p a b c _ _ S' d
  rw [a S' d, b S' d, c.1]
theorem supFilterUpwardsGt (h : G W S U f) (h' : G W S U' f') : G W S (U ⊔ U') fun p _ _ S' => f p S' ⊔ f' p S' := by
  refine ⟨h.1.sup h'.1, ?_⟩
  filter_upwards [h.2, h'.2, ((evalEqPow W r Ω R).2.2.2 U U' h.1 h'.1).1] with p a b c _ _ S' d
  rw [a S' d, b S' d, c.2.1]
theorem powGt_45 (h : G W S U f) (n : ℕ) : G W S (U ^ n) fun p _ _ S' => f p S' ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, one_eq_span]
    exact spanInProof_10 evalEqPow r (Set.finite_singleton 1) (.of_forall fun p _ _ S' _ => by rw [pow_zero, one_eq_span, Set.image_singleton, submoduleEqW])
  | succ n ih => simpa only [pow_succ] using aevalIdentityIdentity_49 evalEqPow r ih h
theorem fgDefMapSpanGt (h : G W S U f) (a : ℕ) : G W S (U.map (S.T a)) fun p _ _ S' => (f p S').map (S'.T a) := by
  obtain ⟨s, n, rfl⟩ := fg_def.1 h.1
  rw [map_span]
  refine spanInProof_10 evalEqPow r (n.image _) ?_
  filter_upwards [h.2, (evalEqPow W r Ω R).2.2.1 s n, (eventually_all_finite n).2 fun g _ => r.mem R g] with p b c m _ _ S' d
  rw [b S' d, c.1, map_span, Set.image_image, Set.image_image]
  refine congrArg _ (Set.image_congr fun g k => ?_)
  have i := wMembership_5 d.lam.2
  show S'.τ (S'.lam⁻¹ ^ a * submoduleInProof_2 _ g) = submoduleInProof_2 _ (S.τ (S.lam⁻¹ ^ a * g))
  rw [d.lam.1, ← submoduleIdentity_24 d.lam.2, ← submoduleIdentity_13 i, ← submoduleIdentity_6 (pow_mem i a) (m g k), d.τ _ (mul_mem (pow_mem i a) (m g k))]
variable (S)
theorem spanFiniteRangeGt_2 : G W S S.V fun _ _ _ S' => S'.V :=
  spanInProof_10 evalEqPow r (Set.finite_range _) (.of_forall fun p _ _ S' d => by rw [mvPowerSeries_3.V, d.x, Set.range_comp])
theorem powGt_57 (n : ℕ) : G W S (S.V ^ n) fun _ _ _ S' => S'.V ^ n := powGt_45 evalEqPow r (spanFiniteRangeGt_2 S evalEqPow r) n
theorem spanFiniteRangeGt : G W S S.P fun _ _ _ S' => S'.P :=
  spanInProof_10 evalEqPow r ((Set.finite_range _).insert 1) (.of_forall fun p _ _ S' d => by
    rw [mvPowerSeries_3.P, d.y, Set.image_insert_eq, submoduleEqW, ← Set.range_comp]
    exact congrArg (fun u => span _ (insert 1 (Set.range u))) (funext fun i => algebraMapEqSubmodule _))
theorem submoduleGt_51 : G W S S.submoduleInProof_109 fun _ _ _ S' => S'.submoduleInProof_109 := by
  refine spanInProof_10 evalEqPow r (Set.finite_range _) ?_
  filter_upwards [eventually_all.2 fun i => r.mem R (S.φ (S.x i))] with p m _ _ S' d
  rw [mvPowerSeries_3.submoduleInProof_109, ← Set.range_comp]
  refine congrArg (fun u => span _ (Set.range u)) (funext fun i => ?_)
  rw [d.x, d.lam.1, Function.comp_apply, Function.comp_apply, d.φ, submoduleIdentity_6 (aMemW_2 d.lam.2) (m i)]
theorem powGtSuccGt (n : ℕ) : ∀ a, G W S (S.E n a) fun _ _ _ S' => S'.E n a := by
  induction n with
  | zero => exact fun a => powGt_57 S evalEqPow r _
  | succ n ih => exact fun a => supFilterUpwardsGt evalEqPow r (powGt_57 S evalEqPow r _) (fgDefMapSpanGt evalEqPow r (ih _) a)

end
end UniformBoundedness.RelativeReductionModP.FgDefMulInvCancelRightTheory
namespace UniformBoundedness.RelativeReductionModP
open UniformBoundedness.ReductionModP hiding subringPadicAlgCl Wf KillingFormToSubmoduleCondition CharZeroCardCondition ProCondition ProConditionCharPCondition ProConditionFiniteDimensional FullCondition_2 ValuationCondition Dv SubmoduleCharZeroCondition UniformBoundsGeneralPosition FiniteDimensionalFinrankCondition_2 SubringContainsSpecialLinear FrameValuationCondition FullCondition_3 FullConditionCharZeroCondition ValuationCondition_8
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open FgDefMulInvCancelRightTheory Filter Submodule
theorem subtypeEqIdeal (evalEqPow : ProConditionCharPCondition 𝕜) : FullCondition_2 𝕜 := fun W r ν a n e Ω Y R _ _ _ _ _ _ _ _ _ _ _ _ S ok primeInProof => by
  haveI := instEqTopIffSubfieldClass (𝕜 := 𝕜)
  obtain ⟨t₁, t₂, t₃⟩ := ok.tow
  haveI : IsScalarTower 𝕜 Ω R := .of_algebraMap_eq fun q => by
    rw [IsScalarTower.algebraMap_apply 𝕜 Y R, IsScalarTower.algebraMap_apply 𝕜 Ω Y, ← IsScalarTower.algebraMap_apply Ω Y R]
  obtain ⟨⟨D₁, f₁⟩, ⟨D₂, f₂⟩, D, f₃, j0Impl, hτ⟩ := ok.fr
  obtain ⟨g₀, g0Impl⟩ : ∃ g, S.τ g ≠ 0 := by_contra fun k => ok.mNePolynomial.2.1 (LinearMap.ext fun g => by_contra fun z => k ⟨g, z⟩)
  obtain ⟨Δ, d1, d2, d3⟩ := primeInProof.del
  have fd : FiniteDimensional Y R := ⟨fg_def.2 ⟨_, Set.finite_range _, ok.bas.2.1⟩⟩
  have V := powGt_57 S evalEqPow r
  have c := Set.finite_le_nat ν.c
  filter_upwards [(indFinBasis W r Ω Ω).2 _ _ _ f₁, (indFinBasis W r Y Y).2 _ _ _ f₂, (indFinBasis W r R R).2 _ _ _ f₃,
    matrixEqSubmodule_3 (S.φ : R →+* R) r (S.φ.restrictScalars 𝕜).commutes (hτ g₀ ▸ g0Impl),
    oneIdentity_36 r j0Impl, oneIdentity_36 r ok.mNePolynomial.1, oneIdentity_36 r g0Impl, r.mem R g₀, oneIdentity_36 r d2, eventually_all.2 fun b => r.mem R (S.φ (S.z b)),
    (evalEqPow W r 𝕜 R).2.2.1 _ (Set.finite_range S.x), (evalEqPow W r Ω Y).2.2.1 _ (Set.finite_range S.y),
    (evalEqPow W r Y R).2.2.1 _ (Set.finite_range S.m), r.ind Y R _ _ ok.bas.1, (indFinBasis W r Y R).1 fd, (V ν.d).2,
    (V _).le (aevalIdentityIdentity_49 evalEqPow r (spanFiniteRangeGt S evalEqPow r) (V _)) ok.int.1,
    (eventually_all_finite c).2 fun j _ => (V j).2.and (powGt_45 evalEqPow r (spanFiniteRangeGt S evalEqPow r) j).2,
    (submoduleGt_51 S evalEqPow r).le (V _) ok.mNePolynomial.2.2.1, (V _).le (aevalIdentityIdentity_49 evalEqPow r (submoduleGt_51 S evalEqPow r) (V _)) ok.mNePolynomial.2.2.2,
    (eventually_all_finite c).2 fun j k => (fgDefMapSpanGt evalEqPow r (aevalIdentityIdentity_49 evalEqPow r (V _) (powGtSuccGt S evalEqPow r n a)) _).le
      (aevalIdentityIdentity_49 evalEqPow r (V j) (powGtSuccGt S evalEqPow r n a)) (primeInProof.adjoinLeSubmodule j k), (V e).2, (V (e + a - (ν.κ + 1))).2, (powGtSuccGt S evalEqPow r n a).2]
    with p h1 h2 h3 h4 reprInProof_2 ul inlInrSubmodule lamBinEntropy reprInProof_6 idealMvPolynomial k1Impl k2Impl k3 k4 k5 v1 v2 v3 gLePow isDedekindDomainHeightOneSpectrum v6 hCardEqCardFin hAlgebraMapIdentity_21 hResidue _ _ _ _ _ _
  obtain ⟨β, b1Impl, b2Impl⟩ := h4
  obtain ⟨D', f', d'⟩ := h3
  have cm : ∀ x, β (algebraMap (ValuationSubringOverCondition (W Ω p)) _ x) = algebraMap _ _ x := fun x => by
    obtain ⟨x, -, rfl⟩ := surjectiveSubmodule x
    rw [algebraMapEqSubmodule, b1Impl.2]; exact congrArg _ (S.φ.commutes x)
  let S' : mvPowerSeries_3 ν (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W Y p)) (ValuationSubringOverCondition (W R p)) := ⟨submoduleInProof_2 _ ∘ S.t, submoduleInProof_2 _ ∘ S.y, submoduleInProof_2 _ ∘ S.x, submoduleInProof_2 _ ∘ S.m, ⟨β, cm⟩, submoduleInProof_2 _ S.lam,
    ⟨⟨fun g => letIToAlgebra β (g / submoduleInProof_2 _ (arithmeticEqMvPolynomial D (S.φ ∘ S.z))), fun x y => by rw [add_div, addIdentity_616]⟩, fun x g => by
      show letIToAlgebra β (x • g / _) = x • letIToAlgebra β (g / _)
      rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← mulIdentity_157, cm]⟩⟩
  have d : mvPowerSeries W S p S' := ⟨rfl, rfl, b1Impl.2, ⟨rfl, ul⟩, fun g m => by
    show letIToAlgebra β (_ / _) = _
    rw [hτ, div_eq_mul_inv, div_eq_mul_inv, ← submoduleIdentity_24 reprInProof_2, ← submoduleIdentity_6 m (wMembership_5 reprInProof_2), (b2Impl _ (mul_mem m (wMembership_5 reprInProof_2))).2]⟩
  have e2 : Sum.elim (algebraMap (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W Y p)) ∘ S'.t) S'.y = submoduleInProof_2 _ ∘ Sum.elim (algebraMap Ω Y ∘ S.t) S.y :=
    funext fun i => by cases i; exacts [algebraMapEqSubmodule _, rfl]
  have e3Impl : S'.z = submoduleInProof_2 _ ∘ S.z := by rw [mvPowerSeries_3.z, e2]; exact funext fun i => algebraMapEqSubmodule _
  have finiteIndexInProof_19 : arithmeticEqMvPolynomial D' (S'.φ ∘ S'.z) = submoduleInProof_2 _ (arithmeticEqMvPolynomial D (S.φ ∘ S.z)) := by
    rw [arithmeticEqMvPolynomial, arithmeticEqMvPolynomial, submoduleEqMatrix (Matrix.of fun i j => D i ((S.φ ∘ S.z) j)) fun i j => (d' i _ (idealMvPolynomial j)).1, e3Impl]
    exact congrArg Matrix.det (Matrix.ext fun i j => (congrArg (D' i) (d.φ _)).trans (d' i _ (idealMvPolynomial j)).2)
  have natDegreeEqQ := fun U x => ((evalEqPow W r Ω R).2.1 p U x).1
  refine ⟨S', ⟨⟨towerImpl ok.tow.1, towerImpl ok.tow.2.1, towerImpl ok.tow.2.2⟩, ok.two, ⟨h1.imp fun _ h => h.1, ?_, D', ?_, ?_, fun g => ?_⟩, ?_, ?_,
    ⟨k4, ?_, fun l => ?_⟩, ⟨v2 S' d, fun j k g m => ?_⟩, ul, fun z => inlInrSubmodule ?_, gLePow S' d, isDedekindDomainHeightOneSpectrum S' d⟩,
    ⟨primeInProof.le, fun j k => v6 j k S' d, submoduleInProof_2 _ Δ, ?_, reprInProof_6, fun g m => ?_⟩, rfl, rfl, rfl, hResidue S' d⟩
  · rw [e2]; exact h2.imp fun _ h => h.1
  · rw [e3Impl]; exact f'
  · rw [finiteIndexInProof_19]; exact reprInProof_2
  · rw [finiteIndexInProof_19]; rfl
  · rw [d.x, Set.range_comp (submoduleInProof_2 _), ← k1Impl.1]
    rintro _ (rfl | ⟨i, rfl⟩)
    · rw [← submoduleEqW]; exact submoduleMemGrpOver (ok.lin (.inl rfl))
    · rw [d.y, Function.comp_apply, Function.comp_apply, algebraMapEqSubmodule]; exact submoduleMemGrpOver (ok.lin (.inr ⟨i, rfl⟩))
  · rw [d.y, Set.range_comp]; exact k2Impl.2 ok.top
  · show span _ (Set.range (submoduleInProof_2 _ ∘ S.m)) = ⊤
    rw [Set.range_comp, ← k3.1, ok.bas.2.1, subIdentity_2]
  · exact (v1 S' d).ge (submoduleMemGrpOver (ok.bas.2.2 l))
  · obtain ⟨g, m1, prodEqMul, rfl⟩ := natDegreeEqQ _ _ (((v3 j k).1 S' d).le m)
    rw [(k5.2 g prodEqMul).2, algebraMapEqSubmodule]
    exact ((v3 j k).2 S' d).ge (submoduleMemGrpOver (ok.int.2 j k g m1))
  · rw [← d.τ _ lamBinEntropy, z, LinearMap.zero_apply]
  · exact (hCardEqCardFin S' d).ge (submoduleMemGrpOver d1)
  · obtain ⟨g, m1, prodEqMul, rfl⟩ := natDegreeEqQ _ _ ((hResidue S' d).le m)
    rw [← submoduleIdentity_6 (aMemW_2 reprInProof_6) prodEqMul]
    exact (hAlgebraMapIdentity_21 S' d).ge (submoduleMemGrpOver (d3 g m1))
end UniformBoundedness.RelativeReductionModP
