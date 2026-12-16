import P.MixedShimuraVarieties.MixedLieSubalgebras.BallCondition
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.JacobiForms.CastAddToC
import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionCondition
import P.SpecialClosureComplexity.HilbertFunctionBounds.EvalLePow
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open Matrix PureShimura PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition PureShimura.AdelicGaloisAction.arithmeticActionSubring OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory SubmoduleFinAttributeCandData
open SiegelModularVarieties (matrixSymplecticGroup idealMvPowerSeries_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] PureShimuraBounds.A

open Polynomial in
theorem subringInProof_14 {R : ℕ} {c : ℤ} (h : PureShimuraBounds.IsAlgebraicSubringCondition R (c : ℚ)) : |c| ≤ R := by
  obtain ⟨P, p0, -, b, e⟩ := h
  rcases eq_or_ne c 0 with rfl | c0
  · simp
  obtain ⟨Q, q, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P p0 0
  generalize rootMultiplicity 0 P = k at q
  rw [map_zero, sub_zero] at q n
  replace e : P.eval c = 0 := Int.cast_injective (α := ℚ) ((aeval_algebraMap_apply_eq_algebraMap_eval c P).symm.trans (e.trans Int.cast_zero.symm))
  rw [q, eval_mul, eval_pow, eval_X, mul_eq_zero_iff_left (pow_ne_zero k c0)] at e
  have := b (0 + k)
  rw [q, coeff_X_pow_mul] at this
  exact (Int.le_of_dvd (abs_pos.2 (mt X_dvd_iff.2 n)) ((abs_dvd _ _).2 ((dvd_abs _ _).2 (IsRoot.dvd_coeff_zero e)))).trans this
theorem factorialBound_4 {μ : Type} [Fintype μ] {n X : ℕ} {M : Matrix μ (Fin n) ℤ} (inj : ∀ s, M *ᵥ s = 0 → s = 0) {s : Fin n → ℤ}
    (hM : ∀ i j, |M i j| ≤ X) (ht : ∀ i, |(M *ᵥ s) i| ≤ X) (j) : |s j| ≤ (n.factorial * (Fintype.card μ * (X * X)) ^ n : ℕ) := by
  have d : (Mᵀ * M).det ≠ 0 := fun z => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    refine v0 (inj v (dotProduct_self_eq_zero.1 ?_))
    have := congrArg (v ⬝ᵥ ·) e
    simp only [dotProduct_zero] at this
    rwa [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
  have b (f t : μ → ℤ) (p : ∀ i, |f i| ≤ X) (q : ∀ i, |t i| ≤ X) : |∑ i, f i * t i| ≤ (Fintype.card μ * (X * X) : ℕ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * X) fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul (p i) (q i) (abs_nonneg _) (Int.natCast_nonneg _))).trans_eq (by simp))
  have a := det_le (A := (Mᵀ * M).updateCol j ((Mᵀ * M) *ᵥ s)) (abv := AbsoluteValue.abs)
    (x := ((Fintype.card μ * (X * X) : ℕ) : ℤ)) fun i k => by
      rw [updateCol_apply, ← mulVec_mulVec]
      split_ifs
      exacts [b _ _ (hM · i) ht, b _ _ (hM · i) (hM · k)]
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Fintype.card_fin,
    AbsoluteValue.abs_apply, Pi.smul_apply, smul_eq_mul, abs_mul, nsmul_eq_mul] at a
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans (a.trans_eq (by push_cast; rfl))
theorem elimBound_6 {α : Type} {n n' m : ℕ} {e : Fin n ⊕ Fin n' ≃ Fin m} {x : Fin n → α} {x' : Fin n' → α} (P : α → Prop) :
    (∀ i, P (elimBound_2 e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  ⟨fun h => ⟨fun i => by simpa [elimBound_2] using h (e (.inl i)), fun i => by simpa [elimBound_2] using h (e (.inr i))⟩, fun h i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    exacts [by simpa [elimBound_2] using h.1 i, by simpa [elimBound_2] using h.2 i]⟩
theorem rangeInclusionEqSum {g n : ℕ} (b : Fin n → matrixSymplecticGroup g ℤ) (a : MatrixMvPolynomialCondition n ℤ) (p q) : rangeInclusion ℤ b a p q = ∑ i, a i * b i p q := by
  rw [rangeInclusionCast, Matrix.sum_apply]; rfl
theorem rBound_24 {g R : ℕ} {B : SubmoduleFinAttributeCandData g} {b : Fin B.DsImpl.n → matrixSymplecticGroup g ℤ} (s : MixedShimuraBounds.genSubgroupEquiv B R) (ρ : B.ρ = rangeInclusion ℚ b) (i p q) : |b i p q| ≤ R := by
  have := s.2.2.2 i p q
  rw [ρ, rangeInclusionEqDerivation] at this
  exact subringInProof_14 this

variable {g : ℕ} {B B' : SubmoduleFinAttributeCandData g} {B₂ : SubmoduleFinAttributeCandData (g + g)} {E₂ : Dt} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.DsImpl.n → matrixSymplecticGroup g ℤ} {b' : Fin B'.DsImpl.n → matrixSymplecticGroup g ℤ} {b₂ : Fin B₂.DsImpl.n → matrixSymplecticGroup (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ} (h : matrixInProof_25 e e₂ b b' b₂ Λ)
include h
theorem matrixInProof_25.logHeightLeFinrank_2 {R : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl R) (hg : g ≤ R) (n1 : B.DsImpl.n ≤ R) (n2Impl : B'.DsImpl.n ≤ R) (toNNRealSubmodule : B₂.DsImpl.n ≤ R) (s1 : ∀ i p q, |b i p q| ≤ R)
    (s2 : ∀ i p q, |b' i p q| ≤ R) (s3Impl : ∀ i p q, |b₂ i p q| ≤ R) (i k) : |Λ i k| ≤ PureShimuraBounds.A 9 R := by
  obtain ⟨a, d, a', d', w⟩ := gEqInl (e₂ := e₂) (Pi.single k (1 : ℤ))
  have o : ∀ j, |(Pi.single k 1 : MatrixMvPolynomialCondition E₂.n ℤ) j| ≤ (1 : ℕ) := fun j => by rw [Pi.single_apply]; split_ifs <;> simp
  obtain ⟨s, u, v⟩ := h.ex ℤ a d a' d'
  rw [← w] at u
  rw [w, elimBound_6 (|·| ≤ ((1 : ℕ) : ℤ)), elimBound_6 (|·| ≤ ((1 : ℕ) : ℤ)), elimBound_6 (|·| ≤ ((1 : ℕ) : ℤ))] at o
  have : R ≤ R := le_rfl
  have r1 : ((1 : ℕ) : ℤ) ≤ PureShimuraBounds.A 9 R := Int.ofNat_le.2 (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide))
  have m (t : MatrixMvPolynomialCondition B₂.DsImpl.n ℤ) (p : idealMvPowerSeries_2 (g + g) × idealMvPowerSeries_2 (g + g)) : (of (fun (p : idealMvPowerSeries_2 (g + g) × idealMvPowerSeries_2 (g + g)) j => b₂ j p.1 p.2) *ᵥ t) p =
      rangeInclusion ℤ b₂ t p.1 p.2 := (Finset.sum_congr rfl fun j _ => mul_comm (b₂ j p.1 p.2) (t j)).trans (rangeInclusionEqSum b₂ t p.1 p.2).symm
  rw [show Λ i k = elimBound_2 B₂.e s (elimBound_2 e d d') i by rw [← u]; simp]
  refine (elimBound_6 (|·| ≤ (PureShimuraBounds.A 9 R : ℤ))).2 ⟨fun j => (factorialBound_4 (X := R * (1 * R))
    (M := of fun (p : idealMvPowerSeries_2 (g + g) × idealMvPowerSeries_2 (g + g)) j => b₂ j p.1 p.2) (fun t z => h.m₂.inj ((Matrix.ext fun p q =>
      (m t (p, q)).symm.trans (congrFun z _)).trans (map_zero _).symm)) (fun p j => (s3Impl ..).trans (Int.ofNat_le.2 ?_))
      (fun p => ?_) j).trans (Int.ofNat_le.2 ?_),
    (elimBound_6 (|·| ≤ (PureShimuraBounds.A 9 R : ℤ))).2 ⟨fun j => (o.1.2 j).trans r1, fun j => (o.2.2 j).trans r1⟩⟩ i
  · rw [one_mul]; exact Nat.le_mul_self R
  · rw [m, v, reindexIdentity_3, reindex_apply, submatrix_apply]
    rcases (OptimalSubvarieties.e3Impl g g).symm p.1 with x | x <;> rcases (OptimalSubvarieties.e3Impl g g).symm p.2 with y | y
    · exact (congrArg abs (rangeInclusionEqSum b a x y)).trans_le ((FiniteDimensionalMatrixCondition.valuationLePow o.1.1 (s1 · x y)).trans (Int.ofNat_le.2 (Nat.mul_le_mul_right _ n1)))
    · exact Int.natCast_nonneg _
    · exact Int.natCast_nonneg _
    · exact (congrArg abs (rangeInclusionEqSum b' a' x y)).trans_le ((FiniteDimensionalMatrixCondition.valuationLePow o.2.1 (s2 · x y)).trans (Int.ofNat_le.2 (Nat.mul_le_mul_right _ n2Impl)))
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat) in
theorem matrixInProof_25.castBound (l : OptimalSubvarieties.submoduleFrame) (G : OptimalSubvarieties.DomIntegralIdentityFinFaceData) (x : LieCanonicalHeightsAddBoundGraphData) (smImpl : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition) {R₀ R : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl R) (sz : PureShimuraBounds.ValInvImpTheory.TotalDegreeCondition B₂.E R) (n₂ : E₂.n ≤ R)
    (hA : ∀ i k, |Λ i k| ≤ R) (re : PureShimuraBounds.SubMembershipArithmeticAction_5 E₂ R₀) (leCiSupBddAboveRangeLe : PureShimuraBounds.FlipConditionCondition E₂ R₀ R) : ∃ c ≤ PureShimuraBounds.A 36 R, ∀ U N y, E₂.SubSubmoduleCondition U y → E₂.MatrixSubmoduleCondition U N →
    ∃ N' ≤ (N + 2) ^ c, B₂.E.MatrixSubmoduleCondition (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨a, _, ha⟩ := smImpl B₂.E R factorialBoundIdentity sz
  obtain ⟨k, cardFactorial, hk⟩ := PureShimuraBounds.ValInvImpTheory.evalLePow_5 ((C E₂.n * (C R * (C R * .X ^ 2)) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk cardFactorial
  have : R ≤ R := le_rfl
  refine ⟨k, cardFactorial.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun U N y o d => ?_⟩
  obtain ⟨γ, hγ, q⟩ := re y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (TorCondition.algebraicIndependentEqZero x.lv x.mulVecLinArithmeticAction t o).1
  obtain ⟨v, idealSpan⟩ := ((x.addBound_3 E₂ _ _ o').2.1 N).1 (TorCondition.mulVecLinInProof t d)
  have s : SubmoduleSpanCondition (U.map (algebraMapIffMul γ).mulVecLin) (R * N ^ 2) := LeAddOneMapMonoTheory.idealBound idealSpan o' fun i => Submodule.subset_span ⟨(idealSpan.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast leCiSupBddAboveRangeLe _ _ N v q o' idealSpan j i⟩
  obtain ⟨N', nb, totalDegreeIffEval⟩ := (ha _ (E₂.n * (R * (R * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (FiniteDimensionalMatrixCondition.adjoinEqTop s fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (TorCondition.castInProof _ _).symm, fun i => FiniteDimensionalMatrixCondition.valuationLePow (hA i) v⟩))).1 _
    (h.evalIdentity.inlEqMvPolynomial (fun w => by rw [matrixCast_4, h.colIdentity]) (h.castInProof_13 l o'.1) o')
  obtain ⟨η, i, j⟩ := h.subgroupEquiv_2 G.f.coefficientNormInProof_4 G.f.coeffX x.lv (inv_mem hγ)
  refine ⟨N', nb.trans (hk _), ?_⟩
  convert TorCondition.mulVecLinInProof i totalDegreeIffEval using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (algebraMapIffMul γ⁻¹), show algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 from (idealIdentityIdentity γ).2, one_mulVec]
omit h

theorem existsSubmoduleD (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (smImpl : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition) {F : ℕ → ℕ} (grImpl : PureShimuraBounds.submoduleCompletion F) (re : PureShimuraBounds.SubmoduleIsHomogeneousCondition F) : MixedShimuraBounds.ContainsSpecialLinearNcardCondition_2 F^[6] := by
  intro g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd
  obtain ⟨b, ρ, m⟩ := rangeInclusionIdentity B.singleIdentity_6
  obtain ⟨b', ρ', m'⟩ := rangeInclusionIdentity B'.singleIdentity_6
  obtain ⟨b₂, ρ₂, m₂⟩ := rangeInclusionIdentity B₂.singleIdentity_6
  obtain ⟨Λ, h⟩ := existsMatrix_8 p p₂ m m' m₂
  have u (R) := (MixedShimuraBounds.rStrictBound grImpl R).le
  have primrecGtUnpair := (u R).trans (u _)
  have flagInProof_2 : PureShimuraBounds.mvPowerSeries_3 E₂ (F R) := ⟨sd.1.trans (u R), ⟨sd.2.1.1.trans (u R), fun i j k => (sd.2.1.2 i j k).trans (Int.ofNat_le.2 (u R))⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := sd.2.2 j; ⟨P, a, b.trans (u R), fun i => (c i).trans (Int.ofNat_le.2 (u R)), d⟩⟩
  obtain ⟨c, cbImpl, hc⟩ := h.castBound a.l a.G x smImpl (R := F (F R)) (sd.1.trans primrecGtUnpair) ⟨s₂.2.2.1.2.1.1.trans primrecGtUnpair, fun i k m =>
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s₂.2.2.1.2.1.2 i k m))).trans primrecGtUnpair⟩ (sd.2.1.1.trans primrecGtUnpair)
    (fun i k => (h.logHeightLeFinrank_2 sd.1 hg s.2.1.2.1.1 s'.2.1.2.1.1 s₂.2.1.2.1.1 (rBound_24 s ρ) (rBound_24 s' ρ') (rBound_24 s₂ ρ₂) i k).trans
      (Int.ofNat_le.2 ((grImpl.le R).trans (u _)))) (re E₂ R sd).1 (re E₂ _ flagInProof_2).2.1
  refine fun G => ⟨_, fun N y o d => (hc G N y o d).imp fun _ q => ⟨q.1.trans (Nat.pow_le_pow_right (by omega)
    (cbImpl.trans (MixedShimuraBounds.powBoundInProof_22 grImpl 4 _))), q.2⟩, fun 𝔥 z z' => and_congr_right fun u => ?_⟩
  obtain ⟨m1, prodEqMul⟩ := (addIff_5 _ _).1 u.1
  refine and_congr ((filterMembership B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (filterMembership B m1) (filterMembership B' prodEqMul))).symm))
    (and_congr h.evalIdentity.intermediateFieldGt ?_)
  rw [h.filterInProof_4 a.l m1 prodEqMul, ← matrixCast_4]
  exact h.evalIdentity.zModIff
theorem impPowLePowRight_2 {F G : ℕ → ℕ} (h : MixedShimuraBounds.ContainsSpecialLinearNcardCondition_2 F) (l : ∀ R, F R ≤ G R) : MixedShimuraBounds.ContainsSpecialLinearNcardCondition_2 G := fun g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd U =>
  (h g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd U).imp fun _ q => ⟨fun N y o d => (q.1 N y o d).imp fun _ q =>
    ⟨q.1.trans (Nat.pow_le_pow_right (by omega) (l R)), q.2⟩, q.2⟩
theorem mulGtPow (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (smImpl : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition) : MixedShimuraBounds.MatrixConditionMulActionCondition := fun _ _ p =>
  impPowLePowRight_2 (existsSubmoduleD a x smImpl p.grImpl.tosubmoduleCompletion p.red) (MixedShimuraBounds.powBoundInProof_28 p.grImpl.tosubmoduleCompletion (by norm_num))
end MixedShimura.T
