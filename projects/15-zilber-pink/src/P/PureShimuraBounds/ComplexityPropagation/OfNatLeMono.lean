import P.PureShimuraBounds.EffectiveWitnesses.StarCondition
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraBounds.ZariskiClosureBounds.MatrixEqSpan

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds
open PureShimura Matrix Finset MvPolynomial PureShimuraBounds.AckLeAckLtAckRightTheory
open PureShimura.Top (dualNumber)
open PureShimuraBounds.K.ForAllDataInProof (denIsIntegral algebraicIndependentAlgebraic_2 intermediateFieldInProof_10 intermediateFieldInProof_11 intermediateFieldSubalgebraGt_2)
variable {F G : Sc} {R R' k n : ℕ} {σ τ υ ι K K' : Type} {L : LieLattice n} {D : Dt} {E : dualNumber}

theorem monotoneSubmoduleCompletion (g : submoduleCompletion F) (R : ℕ) (h : k ≤ 9 := by omega) : A k R ≤ F R := (monotoneInProof_5 h R).trans (g.le R)
theorem le1Impl (g : submoduleCompletion F) (R : ℕ) : R ≤ F R := monotoneSubmoduleCompletion g R (k := 0)
theorem factorialBoundIdentity (g : submoduleCompletion F) (b : ContainsSpecialLinearImpl R) : ContainsSpecialLinearImpl (F R) := b.trans (le1Impl g R)
theorem submoduleCompletionMonotoneIterate (g : submoduleCompletion F) (b : ContainsSpecialLinearImpl R) (h : k ≤ 16384 := by omega) : finrankEqSubmodule^[k] R ≤ F R := (powBoundUnfold b h).trans (monotoneSubmoduleCompletion g R)
theorem up (g : submoduleCompletion F) (R j k : ℕ) (h : j ≤ k := by omega) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (le1Impl g) h R
theorem containsSpecialLinear_2 (g : submoduleCompletion F) (b : ContainsSpecialLinearImpl R) (k : ℕ) : ContainsSpecialLinearImpl (F^[k] R) := b.trans (up g R 0 k)
theorem WithTopCondition.valuationBound_10 (h : WithTopCondition F G) (R k : ℕ) (l : k ≤ 99 := by omega) : F^[k] R ≤ G R := (up h.1 R k 99).trans (h.2 R)
theorem WithTopCondition.valuationBoundContainsSpecialLe (h : WithTopCondition F G) (R : ℕ) : A 9 R ≤ G R := (h.1.le R).trans (h.valuationBound_10 R 1)
theorem b2Impl (b : ContainsSpecialLinearImpl R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b

section
variable (l : R ≤ R')
include l
theorem submoduleInProof_32.mono [CommRing K] {x : σ → K} (h : submoduleInProof_32 R x) : submoduleInProof_32 R' x := fun i => subringMono (h i) l
theorem subringInProof_5.mono [CommRing K] {M : Matrix σ τ K} (h : subringInProof_5 R M) : subringInProof_5 R' M := fun i j => subringMono (h i j) l
theorem submoduleInProof_25.mono (h : submoduleInProof_25 R L) : submoduleInProof_25 R' L := ⟨h.1.trans l, h.2.1.trans l, fun i j k => (h.2.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem submoduleMono (h : mvPowerSeries_3 D R) : mvPowerSeries_3 D R' := ⟨h.1.trans l, (submoduleInProof_25.mono l ⟨h.1, h.2.1⟩).2, fun j => subringMono (h.2.2 j) l⟩
theorem SubringCoeffCondition.mono {U : CoeffConstantZeroCondition n} (h : SubringCoeffCondition R U) : SubringCoeffCondition R' U := le_trans h (Submodule.span_mono fun _ a => ⟨a.1, a.2.mono l⟩)
theorem SubringMonoCondition.mono (h : SubringMonoCondition R E) : SubringMonoCondition R' E := le_trans h (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, subringMono a.2 l⟩)
theorem submoduleAddSubmonoid.mono {J r U} {A : ElimZeroCondition r} {P : Lie.IntermediateFieldMatrixSubmoduleData L J E A U} (h : submoduleAddSubmonoid R P) : submoduleAddSubmonoid R' P := ⟨h.1.mono l, fun i => (h.2 i).imp (.mono l) (.mono l)⟩
theorem SubmoduleTopCondition_4.mono {P} (h : SubmoduleTopCondition_4 R D E P) : SubmoduleTopCondition_4 R' D E P := ⟨submoduleMono l h.1, h.2.1.mono l, h.2.2.imp fun _ a => ⟨a.1, fun j => (a.2 j).mono l⟩⟩
theorem SubmoduleForAllDataCondition.mono {U} (h : SubmoduleForAllDataCondition R D U) : SubmoduleForAllDataCondition R' D U :=
  ⟨h.1.mono l, h.2.1, h.2.2.imp fun _ a => ⟨a.1.mono l, a.2.imp fun _ c => ⟨c.1.trans l, c.2⟩⟩⟩
theorem MatrixLieCondition_3.mono (h : MatrixLieCondition_3 R D) : MatrixLieCondition_3 R' D :=
  let ⟨s, J, j, E, r, A, P, a, b, c, d, e⟩ := h; ⟨submoduleMono l s, J, j, E, r, A, P, a, b, c, d, e.mono l⟩
theorem MatrixContainsSpecialLinearCondition_2.mono {c 𝔱} (h : MatrixContainsSpecialLinearCondition_2 R D c 𝔱) : MatrixContainsSpecialLinearCondition_2 R' D c 𝔱 := ⟨submoduleMono l h.1, h.2.1, h.2.2.1.mono l, h.2.2.2.mono l⟩
theorem CutOutInWeightSubmoduleCondition.mono {y t} (h : CutOutInWeightSubmoduleCondition R D y t) : CutOutInWeightSubmoduleCondition R' D y t := ⟨h.1, h.2.1.mono l, h.2.2.1.mono l, fun i => subringInProof_5.mono l (h.2.2.2 i)⟩
theorem ArgCondition_2.mono {t H φ c} (h : ArgCondition_2 R D t H φ c) : ArgCondition_2 R' D t H φ c := ⟨h.1, submoduleMono l h.2.1, subringInProof_5.mono l h.2.2.1, h.2.2.2.mono l⟩
variable {m : ℕ} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ} {y : MatrixMvPolynomialCondition D.n ℝ}
theorem SubmonoidSubalgebraCondition.mono {φ : Matrix (Fin D.n) (Fin k) ℚ} {e} (h : SubmonoidSubalgebraCondition R ρ ψ a y φ e) : SubmonoidSubalgebraCondition R' ρ ψ a y φ e :=
  ⟨h.1, subringInProof_5.mono l h.2.1, h.2.2.imp fun _ a => ⟨fun i j => matrixInProof_46 (a.1 i j) l, a.2⟩⟩
theorem SubalgebraSubringLieData.mono {z t e} (h : SubalgebraSubringLieData R ρ ψ a y z t e) : SubalgebraSubringLieData R' ρ ψ a y z t e :=
  let ⟨s1, s2, s3Impl, s4Impl, cardGt, synthInstanceCheckSynthOrder⟩ := h.sz
  ⟨⟨h.existsMvPolynomialIdeal.1, h.existsMvPolynomialIdeal.2.mono l⟩, ⟨s1.trans l, fun i => subringInProof_5.mono l (s2 i), subringInProof_5.mono l s3Impl, subringInProof_5.mono l s4Impl, cardGt.mono l, fun i => subringInProof_5.mono l (synthInstanceCheckSynthOrder i)⟩, fun i =>
    let ⟨H, φ, c, y', t', p, q, u⟩ := h.sub i
    ⟨H, φ, c, y', t', p.mono l, q.mono l, fun j => let ⟨H', φ', c', e', p, q, v, w⟩ := u j; ⟨H', φ', c', e', p.mono l, q, v, w.mono l⟩⟩⟩
theorem addSubgroupInProof_2.mono {t} (h : addSubgroupInProof_2 R D y t) : addSubgroupInProof_2 R' D y t := let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d.mono l⟩
theorem PlaceValuationIdentityCondition.mono (h : PlaceValuationIdentityCondition R D) : PlaceValuationIdentityCondition R' D := let ⟨y, t, c⟩ := h; ⟨y, t, c.mono l⟩
theorem ValuationSubringOverCondition.mono [Fintype ι] {J} {ρ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] MinusculeWeights.PrimrecConstCondition ι} (h : ValuationSubringOverCondition R E D J ρ) : ValuationSubringOverCondition R' E D J ρ :=
  ⟨submoduleMono l h.1, h.2.1.mono l, h.2.2.1.mono l, h.2.2.2.1.trans l, fun k => (h.2.2.2.2 k).mono l⟩
end
theorem submoduleIff_6 : mvPowerSeries_3 D R ↔ submoduleInProof_25 R D.L ∧ submoduleInProof_32 R D.y₀ := ⟨fun h => ⟨⟨h.1, h.2.1⟩, submoduleIff_15.1 h.2.2⟩, fun h => ⟨h.1.1, h.1.2, submoduleIff_15.2 h.2⟩⟩
theorem SubmoduleForAllDataCondition.toLexIdentity {U} (h : SubmoduleForAllDataCondition R D U) : Top.SubmoduleForAllDataCondition D U := let ⟨_, f, E, ⟨_, _, p, a, _⟩, r, _, c⟩ := h; ⟨f, E, p, a, r, c⟩
theorem MatrixLieCondition_3.toLexIdentity (h : MatrixLieCondition_3 R D) : InvariantKernel.MatrixLieCondition_3 D := let ⟨_, J, j, E, r, A, P, a, b, c, d, _⟩ := h; ⟨J, j, E, r, A, P, a, b, c, d⟩
theorem addSubgroupInProof_2.toLexIdentity {y t} (h : addSubgroupInProof_2 R D y t) : InvariantKernel.addSubgroupInProof_2 D y t := let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d.existsMvPolynomialIdeal.1⟩
theorem PlaceValuationIdentityCondition.toLexIdentity (h : PlaceValuationIdentityCondition R D) : InvariantKernel.PlaceValuationIdentityCondition D := let ⟨y, t, c⟩ := h; ⟨y, t, c.toLexIdentity⟩

section
variable [CommRing K] [CommRing K'] {x y : K}
theorem algebraMapIff_2 (f : K →+* K') (h : IsAlgebraicSubringCondition R x) : IsAlgebraicSubringCondition R (f x) := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply f.toIntAlgHom x P).trans ((congrArg _ p.2.2.2).trans (map_zero _))⟩
theorem memLiftsLiftsIffCoeffLifts (f : K →+* K') (i : Function.Injective f) (h : IsAlgebraicSubringCondition R (f x)) : IsAlgebraicSubringCondition R x := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  i (((Polynomial.aeval_algHom_apply f.toIntAlgHom x P).symm.trans p.2.2.2).trans (map_zero f).symm)⟩
theorem filterIff_2 (b : ContainsSpecialLinearImpl R) : IsAlgebraicSubringCondition R (1 : K) := Int.cast_one (R := K) ▸ subringInProof_14 (Int.ofNat_le.2 (b2Impl b (k := 1))) (b2Impl b)
theorem rBound_9 {c : ℤ} (h : IsAlgebraicSubringCondition R c) : |c| ≤ R := by
  simpa using ((denIsIntegral R c (algebraMapIff_2 (Int.castRingHom ℂ) h)).2.2.2.2.2.2 c (by simp)).2
theorem submoduleSingle [DecidableEq σ] (b : ContainsSpecialLinearImpl R) (i : σ) : submoduleInProof_32 R (Pi.single i 1 : σ → K) := fun j => by
  rw [Pi.single_apply]; split_ifs; exacts [filterIff_2 b, subringCard (b2Impl b)]
theorem subringInProof_5.map (f : K →+* K') {M : Matrix σ τ K} (h : subringInProof_5 R M) : subringInProof_5 R (M.map f) := fun i j => algebraMapIff_2 f (h i j)
variable (g : submoduleCompletion F) (b : ContainsSpecialLinearImpl R)
include g b
theorem subringMonoSubringCard_2 (h : IsAlgebraicSubringCondition R x) (h' : IsAlgebraicSubringCondition R y) : IsAlgebraicSubringCondition (F R) (x + y) := subringMono (subringCard_3 h h' (b2Impl b)) (submoduleCompletionMonotoneIterate g b)
theorem subringMonoSubringCard (h : IsAlgebraicSubringCondition R x) (h' : IsAlgebraicSubringCondition R y) : IsAlgebraicSubringCondition (F R) (x * y) := subringMono (subringCard_2 h h' (b2Impl b)) (submoduleCompletionMonotoneIterate g b)
theorem subringCardSubringMono (h : IsAlgebraicSubringCondition R x) (h' : IsAlgebraicSubringCondition R y) : IsAlgebraicSubringCondition (F R) (x - y) := by
  have := subringCard_3 (subringMono h (xLePow_2 4 R)) (subringCard_2 (subringInProof_14 (c := -1) (by simpa using b2Impl b (k := 1)) (b2Impl b)) h' (b2Impl b)) ((b2Impl b).trans (xLePow_2 4 R))
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
  exact subringMono this (submoduleCompletionMonotoneIterate g b (k := 8))
theorem zeroSubSubringCard (h : IsAlgebraicSubringCondition R x) : IsAlgebraicSubringCondition (F R) (-x) := zero_sub x ▸ subringCardSubringMono g b (subringCard (b2Impl b)) h
theorem sumMembership_12 {s : Finset ι} {f : ι → K} (c : #s ≤ R) (h : ∀ a ∈ s, IsAlgebraicSubringCondition R (f a)) : IsAlgebraicSubringCondition (F R) (∑ a ∈ s, f a) := subringMono (sumMembership_3 c h) (submoduleCompletionMonotoneIterate g b)
theorem prodMembership_2 {s : Finset ι} {f : ι → K} (c : #s ≤ R) (h : ∀ a ∈ s, IsAlgebraicSubringCondition R (f a)) : IsAlgebraicSubringCondition (F R) (∏ a ∈ s, f a) := subringMono (prodIffFilter c h) (submoduleCompletionMonotoneIterate g b)
theorem sumMemMul {s : Finset ι} {u v : ι → K} (c : #s ≤ R) (h : submoduleInProof_32 R u) (h' : submoduleInProof_32 R v) : IsAlgebraicSubringCondition (F R) (∑ a ∈ s, u a * v a) :=
  subringMono (sumMembership_3 (c.trans (xLePow_2 4 R)) fun a _ => subringCard_2 (h a) (h' a) (b2Impl b)) (submoduleCompletionMonotoneIterate g b (k := 8))
theorem submoduleMembership_120 {s : Finset ι} {f : ι → σ → K} (c : #s ≤ R) (h : ∀ a ∈ s, submoduleInProof_32 R (f a)) : submoduleInProof_32 (F R) (∑ a ∈ s, f a) := fun i =>
  (Finset.sum_apply i s f).symm ▸ sumMembership_12 g b c fun a m => h a m i
theorem subringMembership_15 {s : Finset ι} {f : ι → Matrix σ τ K} (c : #s ≤ R) (h : ∀ a ∈ s, subringInProof_5 R (f a)) : subringInProof_5 (F R) (∑ a ∈ s, f a) := fun i j =>
  (Matrix.sum_apply i j s f).symm ▸ sumMembership_12 g b c fun a m => h a m i j
theorem submoduleInProof_157 [Fintype τ] (c : Fintype.card τ ≤ R) {M : Matrix σ τ K} {v : τ → K} (h : subringInProof_5 R M) (h' : submoduleInProof_32 R v) : submoduleInProof_32 (F R) (M *ᵥ v) :=
  fun i => sumMemMul g b c (h i) h'
theorem mulMemNonunits [Fintype τ] (c : Fintype.card τ ≤ R) {M : Matrix σ τ K} {N : Matrix τ υ K} (h : subringInProof_5 R M) (h' : subringInProof_5 R N) : subringInProof_5 (F R) (M * N) :=
  fun i j => sumMemMul g b c (h i) (h' · j)
theorem submoduleDet [Fintype τ] [DecidableEq τ] (c : Fintype.card τ ≤ R) {M : Matrix τ τ K} (h : subringInProof_5 R M) : IsAlgebraicSubringCondition (F R) M.det := by
  rw [det_apply']
  refine subringMono (sumMembership_3 (R := finrankEqSubmodule^[8] R) ?_ fun p _ => subringCard_2 (subringInProof_14 ?_ ((b2Impl b).trans (xLePow_2 4 R))) (prodIffFilter c fun i _ => h _ i)
    ((b2Impl b).trans (xLePow_2 4 R))) (submoduleCompletionMonotoneIterate g b (k := 12))
  · rw [card_univ, Fintype.card_perm]
    exact ((Nat.factorial_le c).trans (isUnitFactorial R)).trans (powBoundInProof_27 (k := 1) (by omega) R)
  · rw [Int.isUnit_iff_abs_eq.1 (Units.isUnit _)]
    exact Int.ofNat_le.2 ((b2Impl b (k := 1)).trans (xLePow_2 4 R))
theorem powBoundInProof_527 (h : k ≤ R) : 3 ^ k ≤ F R := (derivIdealSheafIterate_pow_le ((b2Impl b).trans (Nat.le_add_right _ _)) (h.trans (Nat.le_add_right _ _))).trans (submoduleCompletionMonotoneIterate g b (k := 1))
theorem addBound_37 (h : k ≤ R) (h' : n ≤ R) : k + n ≤ F R := le_trans (show _ ≤ finrankEqSubmodule R by nlinarith [idealLeValuationBound R]) (submoduleCompletionMonotoneIterate g b (k := 1))
omit b
theorem subringInProof_73 (s : submoduleInProof_25 R L) {v : MatrixMvPolynomialCondition n K} (h : submoduleInProof_32 R v) : subringInProof_5 (F R) (ad L K v) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact sumMemMul g s.1 ((card_fin n).trans_le s.2.1) h fun a => subringInProof_14 (s.2.2 a i j) (b2Impl s.1)
theorem submoduleInProof_215 (s : submoduleInProof_25 R L) {v w : MatrixMvPolynomialCondition n K} (h : submoduleInProof_32 R v) (h' : submoduleInProof_32 R w) : submoduleInProof_32 (F (F R)) (ad L K v *ᵥ w) :=
  submoduleInProof_157 g (factorialBoundIdentity g s.1) (((Fintype.card_fin n).trans_le s.2.1).trans (le1Impl g R)) (subringInProof_73 g s h) (h'.mono (le1Impl g R))
theorem subringInProof_94 (s : submoduleInProof_25 R L) : subringInProof_5 (F^[3] R) (isKillingDistinct L K) := fun i j => by
  have c := fun k => ((Fintype.card_fin n).trans_le s.2.1).trans (up g R 0 k)
  have := PureShimura.L.traceIdentity (L := L) (R := K) (Pi.single i 1) (Pi.single j 1)
  rw [single_one_dotProduct, mulVec_single_one] at this
  exact (show isKillingDistinct L K i j = _ from this) ▸ sumMembership_12 g (containsSpecialLinear_2 g s.1 2) (c 2) fun a _ =>
    mulMemNonunits g (factorialBoundIdentity g s.1) (c 1) (subringInProof_73 g s (submoduleSingle s.1 i)) (subringInProof_73 g s (submoduleSingle s.1 j)) a a
end
theorem linearMapRange_3 {m : ℕ} {φ : Matrix (Fin n) (Fin m) ℚ} (h : subalgebraInProof_3 R φ) : SubringCoeffCondition R (LinearMap.range φ.mulVecLin) :=
  (range_mulVecLin φ).le.trans (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨⟨Pi.single j 1, mulVec_single_one φ j⟩, (h · j)⟩))

end PureShimuraBounds.ComplexityBounds
