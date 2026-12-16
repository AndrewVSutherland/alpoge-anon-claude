module
public import P.FaltingsHeightBounds.ThetaAffineCharts.EquivRefl
public import P.FaltingsHeightBounds.ThetaAffineCharts.IntermediateFieldAdjoin
public import P.FaltingsHeightBounds.ThetaAffineCharts.ExistsBasisLinearIndependent
public import P.FaltingsHeightBounds.ThetaAffineCharts.FormallyEtaleOfIsSeparable

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory Filter Topology InterSubsetInterComplInterTheory

private theorem sumEqDet_5 {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {n : ℕ} (f : M [⋀^Fin n]→ₗ[R] N)
    (A : Matrix (Fin n) (Fin n) R) (w : Fin n → M) :
    f (fun j => ∑ k, A j k • w k) = A.det • f w := by
  classical
  have h1 : f (fun j => ∑ k, A j k • w k) =
      ∑ p : Fin n → Fin n, (∏ j, A j (p j)) • f (fun j => w (p j)) := by
    have := (f : MultilinearMap R (fun _ : Fin n => M) N).map_sum (fun j k => A j k • w k)
    rw [AlternatingMap.coe_multilinearMap] at this
    rw [this]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (f : MultilinearMap R (fun _ : Fin n => M) N).map_smul_univ (fun j => A j (p j))
      (fun j => w (p j))
  have h2 : ∑ p : Fin n → Fin n, (∏ j, A j (p j)) • f (fun j => w (p j)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin n => Function.Bijective p),
        (∏ j, A j (p j)) • f (fun j => w (p j)) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_).symm
    have hnb : ¬ Function.Injective p := fun hi =>
      hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finite.injective_iff_bijective.1 hi⟩)
    rw [f.map_eq_zero_of_not_injective (fun j => w (p j))
      (fun hi => hnb (Function.Injective.of_comp (f := w) hi)), smul_zero]
  have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin n => Function.Bijective p),
        (∏ j, A j (p j)) • f (fun j => w (p j)) =
      ∑ σ : Equiv.Perm (Fin n), (∏ j, A j (σ j)) • f (fun j => w (σ j)) :=
    Finset.sum_bij (fun p h => Equiv.ofBijective p (Finset.mem_filter.1 h).2)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by injection h)
      (fun b _ => ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.bijective⟩,
        Equiv.coe_fn_injective rfl⟩) fun _ _ => rfl
  rw [h1, h2, h3, ← Matrix.det_transpose, Matrix.det_apply', Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hp : f (fun j => w (σ j)) = Equiv.Perm.sign σ • f w := f.map_perm w σ
  rw [hp]
  simp only [Matrix.transpose_apply, Units.smul_def]
  rw [← Int.cast_smul_eq_zsmul R, smul_smul, mul_comm]

private theorem linearIndependentEqTop {L K : Type} [Field L] [Field K] [Algebra L K]
    [CharZero L] {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    LinearIndependent K (fun j => KaehlerDifferential.D L K (x j)) ∧
      Submodule.span K (Set.range fun j => KaehlerDifferential.D L K (x j)) = ⊤ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have := hx.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin L (Set.range x)) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact intermediateFieldAdjoin_3 existsBasisLinearIndependent formallyEtaleOfIsSeparable L K g x
    ⟨hx, inferInstance⟩

private theorem derivationEqKaehlerDifferential {L K : Type} [Field L] [Field K] [Algebra L K] [CharZero L]
    {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    ∃ δ : Fin g → Derivation L K K, (∀ k l, δ k (x l) = if l = k then 1 else 0) ∧
      ∀ a, KaehlerDifferential.D L K a = ∑ k, δ k a • KaehlerDifferential.D L K (x k) := by
  classical
  obtain ⟨hli, hspImpl⟩ := linearIndependentEqTop x hx
  let b := Module.Basis.mk hli hspImpl.ge
  have hb : ∀ k, b k = KaehlerDifferential.D L K (x k) := fun k => by
    simp [b, Module.Basis.mk_apply]
  refine ⟨fun k => (b.coord k).compDer (KaehlerDifferential.D L K), fun k l => ?_, fun a => ?_⟩
  · change b.coord k (KaehlerDifferential.D L K (x l)) = _
    rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  · change _ = ∑ k, b.coord k (KaehlerDifferential.D L K a) • _
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D L K a)]
    simp only [Module.Basis.coord_apply, hb]

private theorem exteriorPowerEqMatrix_2 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (m : TopFormModel L K g) (δ : Fin g → Derivation L K K)
    (hδ : ∀ a, KaehlerDifferential.D L K a =
      ∑ k, δ k a • KaehlerDifferential.D L K (m.coord k : K)) (r : Fin g → K) :
    exteriorPower.ιMulti K g (fun j => KaehlerDifferential.D L K (r j)) =
      ((Matrix.of fun j k => δ k (r j)).det / (m.coeff : K)) • m.algebraMapCoeff L K := by
  have hc : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have mulLeAdd : (fun j => KaehlerDifferential.D L K (r j)) = fun j =>
      ∑ k, (Matrix.of fun j k => δ k (r j)) j k • KaehlerDifferential.D L K (m.coord k : K) := by
    funext j
    rw [hδ (r j)]
    simp only [Matrix.of_apply]
  rw [mulLeAdd, sumEqDet_5, TopFormModel.algebraMapCoeff, smul_smul, Algebra.algebraMap_self,
    RingHom.id_apply, div_mul_cancel₀ _ hc]
  simp only [RingHom.id_apply]

section Analytic

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F}
  {hM : 0 < M}

private def HasFDerivAtFderivCondition (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (δ : Fin g → Derivation L (intermediateFieldInProof_4 hM ρ) (intermediateFieldInProof_4 hM ρ))
    (x : Fin g → intermediateFieldInProof_4 hM ρ) (a : intermediateFieldInProof_4 hM ρ) : Prop :=
  ∀ᶠ z in filterInProof_15 g, HasFDerivAt (equivRefl_2 i τ a)
    (∑ k, equivRefl_2 i τ (δ k a) z • fderiv ℂ (equivRefl_2 i τ (x k)) z) z

private theorem filterUpwardsMapOne (hS : UltrafilterTendstoTendstoCharZero i τ ρ)
    {δ : Fin g → Derivation L (intermediateFieldInProof_4 hM ρ) (intermediateFieldInProof_4 hM ρ)}
    {x : Fin g → intermediateFieldInProof_4 hM ρ}
    (hdmemInProof : ∀ k l, δ k (x l) = if l = k then 1 else 0) (l : Fin g) : HasFDerivAtFderivCondition i τ δ x (x l) := by
  filter_upwards [equivReflIdentity_2 (hM := hM) hS (1 : L),
    equivReflIdentity_2 (hM := hM) hS (0 : L), filterDifferentiableAt hS (x l)]
    with z hz1Impl hz0Impl hd
  simp only [map_one, map_zero] at hz1Impl hz0Impl
  have htermImpl : ∀ k, equivRefl_2 i τ (δ k (x l)) z • fderiv ℂ (equivRefl_2 i τ (x k)) z =
      if l = k then fderiv ℂ (equivRefl_2 i τ (x k)) z else 0 := by
    intro k
    rw [hdmemInProof k l]
    split_ifs <;> simp [hz1Impl, hz0Impl]
  simp_rw [htermImpl]
  simpa using hd.hasFDerivAt

private theorem algebraMapIntermediateField_3 (hS : UltrafilterTendstoTendstoCharZero i τ ρ)
    {δ : Fin g → Derivation L (intermediateFieldInProof_4 hM ρ) (intermediateFieldInProof_4 hM ρ)}
    {x : Fin g → intermediateFieldInProof_4 hM ρ} (l : L) :
    HasFDerivAtFderivCondition i τ δ x (algebraMap L (intermediateFieldInProof_4 hM ρ) l) := by
  filter_upwards [equivReflIdentity_2 (hM := hM) hS (0 : L),
    filterInProof_26 (equivReflIdentity_2 (hM := hM) hS l)] with z hz0Impl hn
  simp only [map_zero] at hz0Impl
  simp only [Derivation.map_algebraMap, hz0Impl, zero_smul, Finset.sum_const_zero]
  exact (hasFDerivAt_const (i l) z).congr_of_eventuallyEq hn

private theorem filterUpwardsFilter (hS : UltrafilterTendstoTendstoCharZero i τ ρ)
    {δ : Fin g → Derivation L (intermediateFieldInProof_4 hM ρ) (intermediateFieldInProof_4 hM ρ)}
    {x : Fin g → intermediateFieldInProof_4 hM ρ} {a b : intermediateFieldInProof_4 hM ρ}
    (ha : HasFDerivAtFderivCondition i τ δ x a) (hb : HasFDerivAtFderivCondition i τ δ x b) : HasFDerivAtFderivCondition i τ δ x (a + b) := by
  filter_upwards [ha, hb, filterInProof_26 (equivReflIdentity_3 hS a b),
    Filter.eventually_all.2 fun k => equivReflIdentity_3 hS (δ k a) (δ k b)] with z hza hzb hn hk
  have h := (hza.add hzb).congr_of_eventuallyEq hn
  convert h using 1
  simp only [map_add, hk, add_smul, Finset.sum_add_distrib]

private theorem filterEventuallyAll (hS : UltrafilterTendstoTendstoCharZero i τ ρ)
    {δ : Fin g → Derivation L (intermediateFieldInProof_4 hM ρ) (intermediateFieldInProof_4 hM ρ)}
    {x : Fin g → intermediateFieldInProof_4 hM ρ} {a b : intermediateFieldInProof_4 hM ρ}
    (ha : HasFDerivAtFderivCondition i τ δ x a) (hb : HasFDerivAtFderivCondition i τ δ x b) : HasFDerivAtFderivCondition i τ δ x (a * b) := by
  have hk : ∀ᶠ z in filterInProof_15 g, ∀ k, equivRefl_2 i τ (δ k (a * b)) z =
      equivRefl_2 i τ a z * equivRefl_2 i τ (δ k b) z + equivRefl_2 i τ b z * equivRefl_2 i τ (δ k a) z := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [equivReflIdentity_3 hS (a * δ k b) (b * δ k a), equivReflIdentity hS a (δ k b),
      equivReflIdentity hS b (δ k a)] with z h1 h2 h3
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h1, h2, h3]
  filter_upwards [ha, hb, filterInProof_26 (equivReflIdentity hS a b), hk] with z hza hzb hn hk
  have h := (hza.mul hzb).congr_of_eventuallyEq hn
  convert h using 1
  simp only [hk, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

private theorem mapZeroInvZero (hS : UltrafilterTendstoTendstoCharZero i τ ρ)
    {δ : Fin g → Derivation L (intermediateFieldInProof_4 hM ρ) (intermediateFieldInProof_4 hM ρ)}
    {x : Fin g → intermediateFieldInProof_4 hM ρ} {a : intermediateFieldInProof_4 hM ρ}
    (ha : HasFDerivAtFderivCondition i τ δ x a) : HasFDerivAtFderivCondition i τ δ x a⁻¹ := by
  by_cases ha0 : a = 0
  · subst ha0
    have h := algebraMapIntermediateField_3 (δ := δ) (x := x) hS (0 : L)
    rw [map_zero] at h
    rwa [inv_zero]
  have hk : ∀ᶠ z in filterInProof_15 g, ∀ k, equivRefl_2 i τ (δ k a⁻¹) z =
      -((equivRefl_2 i τ a z)⁻¹ ^ 2 * equivRefl_2 i τ (δ k a) z) := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [equivReflIdentity_7 hS (a⁻¹ ^ 2 * δ k a), equivReflIdentity hS (a⁻¹ ^ 2) (δ k a),
      equivReflIdentity_5 hS a⁻¹ 2, equivReflIdentity_9 hS a] with z h1 h2 h3 h4
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul, h1, h2, h3, h4]
  filter_upwards [ha, equivReflNeZero hS ha0, filterInProof_26 (equivReflIdentity_9 hS a), hk]
    with z hza hNeInProof hn hk
  have h := ((hasFDerivAt_inv hNeInProof).comp z hza).congr_of_eventuallyEq hn
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, hk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem rangeNatDegree_20 (hS : UltrafilterTendstoTendstoCharZero i τ ρ)
    {δ : Fin g → Derivation L (intermediateFieldInProof_4 hM ρ) (intermediateFieldInProof_4 hM ρ)}
    {x : Fin g → intermediateFieldInProof_4 hM ρ} {a : intermediateFieldInProof_4 hM ρ}
    (q : Polynomial (intermediateFieldInProof_4 hM ρ)) (hq : ∀ n, HasFDerivAtFderivCondition i τ δ x (q.coeff n))
    (h0 : q.eval a = 0) (h1 : q.derivative.eval a ≠ 0) : HasFDerivAtFderivCondition i τ δ x a := by
  classical
  set s := Finset.range (q.natDegree + 1) with hs
  have logHeightLeFinrank : q.eval a = ∑ n ∈ s, q.coeff n * a ^ n := Polynomial.eval_eq_sum_range a
  have hderImpl : q.derivative.eval a =
      ∑ n ∈ s, q.coeff n * (n : intermediateFieldInProof_4 hM ρ) * a ^ (n - 1) := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range]
    intro n
    simp
  set D := ∑ n ∈ s, q.coeff n * (n : intermediateFieldInProof_4 hM ρ) * a ^ (n - 1) with denInProof_12
  have hD : D ≠ 0 := by rwa [hderImpl] at h1
  set u : Fin g → intermediateFieldInProof_4 hM ρ := fun k => ∑ n ∈ s, a ^ n * δ k (q.coeff n)
    with hudef
  have hAddStrictBound_2 : ∀ k, δ k a = -u k * D⁻¹ := by
    intro k
    have h := congrArg (δ k) h0
    rw [logHeightLeFinrank, map_sum, map_zero] at h
    have htermImpl : ∀ n ∈ s, δ k (q.coeff n * a ^ n) = a ^ n * δ k (q.coeff n) +
        q.coeff n * (n : intermediateFieldInProof_4 hM ρ) * a ^ (n - 1) * δ k a := by
      intro n _
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl htermImpl, Finset.sum_add_distrib, ← Finset.sum_mul] at h
    rw [← div_eq_mul_inv, eq_div_iff hD]
    simp only [hudef]
    linear_combination h
  have e1 : ∀ᶠ w in filterInProof_15 g,
      (∑ n ∈ s, equivRefl_2 i τ (q.coeff n) w * equivRefl_2 i τ a w ^ n) = 0 := by
    filter_upwards [equivReflIdentity_2 (hM := hM) hS 0, equivReflIdentity_4 hS s (fun n => q.coeff n * a ^ n),
      (eventually_all_finset s).2 fun n _ => equivReflIdentity hS (q.coeff n) (a ^ n),
      (eventually_all_finset s).2 fun n _ => equivReflIdentity_5 hS a n] with w hw0 hExpBound_14 eventuallyAllFinset hPowEqPowNonneg_9
    simp only [map_zero] at hw0
    rw [← h0, logHeightLeFinrank, hExpBound_14] at hw0
    rw [← hw0]
    exact Finset.sum_congr rfl fun n hn => by rw [eventuallyAllFinset n hn, hPowEqPowNonneg_9 n hn]
  have e1' := filterInProof_26 e1
  have eD : ∀ᶠ w in filterInProof_15 g, equivRefl_2 i τ D w =
      ∑ n ∈ s, equivRefl_2 i τ (q.coeff n) w * (n : ℂ) * equivRefl_2 i τ a w ^ (n - 1) := by
    filter_upwards [equivReflIdentity_4 hS s (fun n => q.coeff n * (n : intermediateFieldInProof_4 hM ρ) * a ^ (n - 1)),
      (eventually_all_finset s).2 fun n _ => equivReflIdentity hS (q.coeff n * (n : intermediateFieldInProof_4 hM ρ)) (a ^ (n - 1)),
      (eventually_all_finset s).2 fun n _ => equivReflIdentity hS (q.coeff n) (n : intermediateFieldInProof_4 hM ρ),
      (eventually_all_finset s).2 fun n _ => equivReflIdentity_2 (hM := hM) hS (n : L),
      (eventually_all_finset s).2 fun n _ => equivReflIdentity_5 hS a (n - 1)] with w hsum hm1 hm2Impl hc hp
    rw [denInProof_12, hsum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := hc n hn
    rw [map_natCast, map_natCast] at hn'
    rw [hm1 n hn, hm2Impl n hn, hn', hp n hn]
  have euImpl : ∀ᶠ w in filterInProof_15 g, ∀ k, equivRefl_2 i τ (u k) w =
      ∑ n ∈ s, equivRefl_2 i τ a w ^ n * equivRefl_2 i τ (δ k (q.coeff n)) w := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [equivReflIdentity_4 hS s (fun n => a ^ n * δ k (q.coeff n)),
      (eventually_all_finset s).2 fun n _ => equivReflIdentity hS (a ^ n) (δ k (q.coeff n)),
      (eventually_all_finset s).2 fun n _ => equivReflIdentity_5 hS a n] with w hsum hm hp
    rw [hudef]
    simp only
    rw [hsum]
    exact Finset.sum_congr rfl fun n hn => by rw [hm n hn, hp n hn]
  have hPowEqDivDiv : ∀ᶠ w in filterInProof_15 g, ∀ k,
      equivRefl_2 i τ (δ k a) w = -equivRefl_2 i τ (u k) w * (equivRefl_2 i τ D w)⁻¹ := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [equivReflIdentity hS (-u k) D⁻¹, equivReflIdentity_7 hS (u k), equivReflIdentity_9 hS D]
      with w hm hn hi
    rw [hAddStrictBound_2 k, hm, hn, hi]
  filter_upwards [e1', eD, euImpl, hPowEqDivDiv, equivReflNeZero hS hD, filterDifferentiableAt hS a,
    (eventually_all_finset s).2 fun n _ => hq n] with z hz0Impl hzDImpl hzu hMinLeRightIdentity_3 hzneImpl distMvPolynomial hZcLeLog_2
  set dX : Fin g → (Fin g → ℂ) →L[ℂ] ℂ := fun k => fderiv ℂ (equivRefl_2 i τ (x k)) z with cardInProof_132
  set uniformPointsSucc := fderiv ℂ (equivRefl_2 i τ a) z with hda
  have hderiv : HasFDerivAt (fun w => ∑ n ∈ s, equivRefl_2 i τ (q.coeff n) w * equivRefl_2 i τ a w ^ n)
      (∑ n ∈ s, (equivRefl_2 i τ (q.coeff n) z • ((n • equivRefl_2 i τ a z ^ (n - 1)) • uniformPointsSucc) +
        equivRefl_2 i τ a z ^ n • ∑ k, equivRefl_2 i τ (δ k (q.coeff n)) z • dX k)) z := by
    refine HasFDerivAt.fun_sum fun n hn => ?_
    exact (hZcLeLog_2 n hn).mul (distMvPolynomial.hasFDerivAt.pow n)
  have hzeroImpl : HasFDerivAt (fun w => ∑ n ∈ s, equivRefl_2 i τ (q.coeff n) w * equivRefl_2 i τ a w ^ n)
      (0 : (Fin g → ℂ) →L[ℂ] ℂ) z :=
    (hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq hz0Impl
  have hf' := hderiv.unique hzeroImpl
  have hgoal : (∑ k, equivRefl_2 i τ (δ k a) z • dX k) = uniformPointsSucc := by
    ext v
    have hvImpl := congrArg (fun f : (Fin g → ℂ) →L[ℂ] ℂ => f v) hf'
    simp only [FunLike.coe_sum, FunLike.coe_add,
      FunLike.coe_smul, FunLike.coe_zero, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, nsmul_eq_mul] at hvImpl
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hMinLeRightIdentity_3, hzu, hzDImpl]
    rw [hzDImpl] at hzneImpl
    set D' := ∑ n ∈ s, equivRefl_2 i τ (q.coeff n) z * (n : ℂ) * equivRefl_2 i τ a z ^ (n - 1)
    have hW : (∑ k, -(∑ n ∈ s, equivRefl_2 i τ a z ^ n * equivRefl_2 i τ (δ k (q.coeff n)) z) * D'⁻¹ *
        dX k v) = -(∑ n ∈ s, equivRefl_2 i τ a z ^ n *
          ∑ k, equivRefl_2 i τ (δ k (q.coeff n)) z * dX k v) * D'⁻¹ := by
      simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_)
      ring
    have hV : D' * uniformPointsSucc v + ∑ n ∈ s, equivRefl_2 i τ a z ^ n *
        ∑ k, equivRefl_2 i τ (δ k (q.coeff n)) z * dX k v = 0 := by
      rw [← hvImpl, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hW]
    field_simp
    linear_combination -hV
  rw [hgoal]
  exact distMvPolynomial.hasFDerivAt

private theorem intermediateFieldAdjoin_38 [CharZero L] (hS : UltrafilterTendstoTendstoCharZero i τ ρ)
    {δ : Fin g → Derivation L (intermediateFieldInProof_4 hM ρ) (intermediateFieldInProof_4 hM ρ)}
    {x : Fin g → intermediateFieldInProof_4 hM ρ}
    (hdmemInProof : ∀ k l, δ k (x l) = if l = k then 1 else 0) (hx : IsTranscendenceBasis L x)
    (a : intermediateFieldInProof_4 hM ρ) : HasFDerivAtFderivCondition i τ δ x a := by
  set E := IntermediateField.adjoin L (Set.range x)
  have hE : ∀ e ∈ E, HasFDerivAtFderivCondition i τ δ x e := by
    intro e he
    induction he using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact filterUpwardsMapOne hS hdmemInProof l
    | algebraMap l => exact algebraMapIntermediateField_3 hS l
    | add y z _ _ hy hz => exact filterUpwardsFilter hS hy hz
    | inv y _ hy => exact mapZeroInvZero hS hy
    | mul y z _ _ hy hz => exact filterEventuallyAll hS hy hz
  have : Algebra.IsAlgebraic E (intermediateFieldInProof_4 hM ρ) := hx.isAlgebraic_field
  have : CharZero (intermediateFieldInProof_4 hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (intermediateFieldInProof_4 hM ρ)).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have : Algebra.IsSeparable E (intermediateFieldInProof_4 hM ρ) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hsep : (minpoly E a).Separable := Algebra.IsSeparable.isSeparable E a
  refine rangeNatDegree_20 hS ((minpoly E a).map (algebraMap E _)) (fun n => ?_) ?_ ?_
  · rw [Polynomial.coeff_map]
    exact hE _ (minpoly E a |>.coeff n).2
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval E a
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval E a)

end Analytic

theorem differentiableOnUnivDifferentiable : ArithmeticAbelianHeightsCondition_63 := by
  intro hAn existsMemOfMeasureNeZeroOfAe g M hM τ hτ L _ i F _ _ ρ hρ m r
  have hS : UltrafilterTendstoTendstoCharZero i τ ρ := ⟨hρ, fun c => differentiableOn_univ.1 (hAn g M τ hτ c).differentiableOn,
    fun Q hQ => existsMemOfMeasureNeZeroOfAe g M τ hτ L i Q hQ⟩
  have : CharZero L := RingHom.charZero i
  obtain ⟨δ, hdmemInProof, hδ⟩ := derivationEqKaehlerDifferential (fun j => (m.coord j : intermediateFieldInProof_4 hM ρ))
    m.isTranscendenceBasis
  set A : Matrix (Fin g) (Fin g) (intermediateFieldInProof_4 hM ρ) := Matrix.of fun j k => δ k (r j) with hA
  have hc : (m.coeff : intermediateFieldInProof_4 hM ρ) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  refine ⟨A.det / (m.coeff : intermediateFieldInProof_4 hM ρ), exteriorPowerEqMatrix_2 m δ hδ r, ?_⟩
  apply measureMonoNull
  have hT : ∀ᶠ z in filterInProof_15 g, ∀ j, HasFDerivAt (equivRefl_2 i τ (r j))
      (∑ k, equivRefl_2 i τ (δ k (r j)) z •
        fderiv ℂ (equivRefl_2 i τ (m.coord k : intermediateFieldInProof_4 hM ρ)) z) z :=
    eventually_all.2 fun j => intermediateFieldAdjoin_38 hS hdmemInProof m.isTranscendenceBasis (r j)
  filter_upwards [hT, equivReflEqMatrix hS A,
    equivReflIdentity hS (A.det / (m.coeff : intermediateFieldInProof_4 hM ρ)) (m.coeff : _)]
    with z hz hdetImpl hmul
  rw [div_mul_cancel₀ _ hc] at hmul
  have hmat : (Matrix.of fun j k : Fin g => fderiv ℂ (equivRefl_2 i τ (r j)) z (Pi.single k 1)) =
      (Matrix.of fun j k => equivRefl_2 i τ (A j k) z) *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (equivRefl_2 i τ (m.coord j : intermediateFieldInProof_4 hM ρ)) z (Pi.single k 1)) := by
    ext j k
    simp only [Matrix.of_apply]
    rw [(hz j).fderiv]
    simp [Matrix.mul_apply, hA]
  change equivRefl_2 i τ (A.det / (m.coeff : intermediateFieldInProof_4 hM ρ)) z *
      (equivRefl_2 i τ (m.coeff : intermediateFieldInProof_4 hM ρ) z *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (equivRefl_2 i τ (m.coord j : intermediateFieldInProof_4 hM ρ)) z (Pi.single k 1)).det) =
      (Matrix.of fun j k : Fin g => fderiv ℂ (equivRefl_2 i τ (r j)) z (Pi.single k 1)).det
  rw [hmat, Matrix.det_mul, ← mul_assoc, ← hmul, hdetImpl]

end Arithmetic.AbelianHeights
