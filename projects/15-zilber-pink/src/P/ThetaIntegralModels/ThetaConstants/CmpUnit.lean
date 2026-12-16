import P.MumfordTateHeights.EffectiveLieBounds.WittVector
import P.SiegelModularVarieties.ThetaCharacteristicMaps.BijOn
import P.ThetaIntegralModels.ThetaConstants.SumIdentity
import P.ThetaIntegralModels.ThetaConstants.MultisetPiGtThree
import P.ThetaIntegralModels.ThetaConstants.NormGtExp
import P.ThetaIntegralModels.ThetaConstants.ProdCexpEqExp

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Arithmetic.AbelianHeights Matrix Complex MvPolynomial SiegelModularVarieties
open SiegelModularVarieties.SchemeSettingImpl (subMemSubmodule subringIdentity toHasDerivAtCondition)

variable {g M : ℕ}

theorem wittVectorEqCoeffIdentity (τ : Pt g) (x : idealMvPowerSeries_2 g → ℝ) (z : Fin g → ℂ) :
    wittVector_6 τ x z = ex (coeffIdentity_3 x ⬝ᵥ coeffEqConstantCoeff x / 2) * prodCexp_2 0 τ (fun j => -x (.inr j)) (coeffEqConstantCoeff x + z) := by
  rw [wittVector_6, prodCexp_2, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (((n j : ℝ) + -x (.inr j) : ℝ) : ℂ)) = ofRealEqOne n - coeffIdentity_3 x := by
    funext j; simp [ofRealEqOne, coeffIdentity_3, sub_eq_add_neg]
  rw [prodInProof, Multiset.map_zero, Multiset.prod_zero, one_mul, cexpInProof, hu, coeffIdentityWittVector, ex, ex, ← exp_add]
  congr 1; ring

theorem wittVectorEqSubringIdentity [NeZero M] (τ : Pt g) (c : toLexInProof g M) (z : Fin g → ℂ) :
    wittVector_6 τ (fun i => ((c i : ℕ) : ℝ) / M) z = subringIdentity c * expInProof_2 M τ z (subMemSubmodule c) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have e : (fun i => -(((c (.inr i) : ℕ) : ℝ) / M)) = fun i => (((subMemSubmodule c).1 i : ℕ) : ℝ) / M +
      ((fun i => if (c (.inr i) : ℕ) = 0 then (0 : ℤ) else -1) i : ℤ) := by
    funext i
    show _ = (((-c (.inr i) : Fin M) : ℕ) : ℝ) / M + _
    rcases SchemeSettingImpl.addEqM (c (.inr i)) with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · have h0 : (c (.inr i) : ℕ) ≠ 0 := fun h0 => by have := (-c (.inr i)).2; omega
      have h' : (((-c (.inr i) : Fin M) : ℕ) : ℝ) + (c (.inr i) : ℕ) = M := by exact_mod_cast h
      simp only [if_neg h0]
      push_cast; field_simp
      linear_combination -h'
  rw [wittVectorEqCoeffIdentity, e, prodCexpIdentity]
  congr 1
  · rw [subringIdentity]
    congr 1
    simp only [dotProduct, coeffEqConstantCoeff, coeffIdentity_3]
    push_cast
    rw [Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  · refine tsum_congr fun n => ?_
    have hb : coeffEqConstantCoeff (fun i => ((c i : ℕ) : ℝ) / M) + z = fun j => z j + (((subMemSubmodule c).2 j : ℕ) : ℂ) / M := by
      funext j
      show _ = z j + ((c (.inl j) : ℕ) : ℂ) / M
      simp [coeffEqConstantCoeff, add_comm]
    rw [hb]
    simp [prodInProof, cexpInProof]

theorem coeffIdentityIdentity_4 [NeZero M] {τ : Pt g} (hτ : τ.IsSymm) (y : idealMvPowerSeries_2 g → ℝ) :
    toHasDerivAtCondition (ringHomBound M τ y) = ex (-(coeffIdentity_3 y ⬝ᵥ finSumFinEquivInProof τ y) / 2) • expInProof_9 M τ (finSumFinEquivInProof τ y) := by
  ext c
  obtain ⟨i, rfl⟩ := subMemSubmodule.surjective c
  refine mul_left_cancel₀ (SchemeSettingImpl.subringIdentityNeZero i) ?_
  rw [SchemeSettingImpl.subringIdentityIdentity_25, ringHomBound, iioIdentity hτ, wittVectorEqSubringIdentity, mul_left_comm]; rfl

theorem sIdentity_64 (hM : 0 < M) (h2 : 2 ∣ M) {τ : Pt g} (hτ : SiegelImpl τ) : ContDiff ℂ 1 (expInProof_9 M τ) ∧
    ∀ (z : Fin g → ℂ) (s : ℂ) (v : Fin g → ℂ),
      s • expInProof_9 M τ z + fderiv ℂ (expInProof_9 M τ) z v = 0 → s = 0 ∧ v = 0 := by
  have hd := fun c => differentiableGt_2 g M τ c hτ
  refine ⟨?_, fun z s v hvImpl => ?_⟩
  · obtain ⟨ε, hε, -, hs⟩ := sumBoundCard g M τ hτ
    refine contDiff_pi.2 fun c => ?_
    have h1 : ContDiff ℂ 1 fun z : Fin g → ℂ => ((0 : arithmeticAbelianHeights g → ℂ), z) := by fun_prop
    have := (hs c).comp_contDiff h1 fun z => ⟨Metric.mem_ball_self hε, Set.mem_univ _⟩
    simpa [Function.comp_def, matrixInProof_77, expInProof_9] using this
  · have hl := Fintype.linearIndependent_iff.1 (Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory.differentiableDifferentiableOnUniv g M τ z hM h2 hτ)
      (fun o => o.elim s v) (by
        rw [Fintype.sum_option, ← hvImpl]
        congr 1
        ext c
        have e1 : fderiv ℂ (expInProof_9 M τ) z v c =
            fderiv ℂ (fun w => expInProof_2 M τ w c) z v := by
          have := fderiv_pi (𝕜 := ℂ) (x := z) (φ := fun c w => expInProof_2 M τ w c) fun c => hd c z
          exact congrFun (congrArg (fun L : (Fin g → ℂ) →L[ℂ] CharZeroDerivationRankGermData g M → ℂ => L v) this) c
        have e2 : v = ∑ j, v j • (Pi.single j 1 : Fin g → ℂ) := by
          ext j; simp [Pi.single_apply]
        rw [e1]
        conv_rhs => rw [e2]
        simp)
    exact ⟨hl none, funext fun j => hl (some j)⟩

theorem existsSIdentitySchemeSetting (hF : IdealMvPolynomialCondition_4) (hM : 0 < M) (h2 : 2 ∣ M) {τ : Pt g} (hτ : SiegelImpl τ) (x : CharZeroDerivationRankGermData g M → ℂ)
    (hx : x ≠ 0) (h : ∀ k (P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ), P.IsHomogeneous k →
      (∀ z, eval (expInProof_9 M τ z) P = 0) → eval x P = 0) :
    ∃ (s : ℂ) (z : Fin g → ℂ), x = s • expInProof_9 M τ z := by
  classical
  obtain ⟨hs, zeroLocusInProof⟩ := sIdentity_64 hM h2 hτ
  obtain ⟨k, hrel⟩ := SchemeSettingImpl.monicEqZero g M hM
  replace hrel := hrel τ hτ
  have hNeInProof := fun z => HomBindEvenIffTwoDvdTheory.zIdentityNeIff g M τ z hM h2 hτ
  have hper : ∀ z, ∃ y ∈ Set.Icc (0 : idealMvPowerSeries_2 g → ℝ) fun _ => 2 * M, ∃ κ : ℂ,
      expInProof_9 M τ z = κ • expInProof_9 M τ (finSumFinEquivInProof τ y) := by
    intro z
    obtain ⟨y, rfl⟩ := zIdentity_36 hτ z
    have hM' : (0 : ℝ) < 2 * M := by positivity
    let l : idealMvPowerSeries_2 g → ℤ := fun i => ⌊y i / (2 * M)⌋
    refine ⟨fun i => y i - l i * (2 * M), ⟨fun i => Int.sub_floor_div_mul_nonneg _ hM',
      fun i => (Int.sub_floor_div_mul_lt _ hM').le⟩, ?_⟩
    have e : finSumFinEquivInProof τ y = finSumFinEquivInProof τ (fun i => y i - l i * (2 * M)) + (2 * M : ℂ) • eqnInProof (fun j => l (.inl j)) +
        (2 * M : ℂ) • τ *ᵥ eqnInProof fun j => -l (.inr j) := by
      have e1 : coeffEqConstantCoeff y = coeffEqConstantCoeff (fun i => y i - l i * (2 * M)) + (2 * M : ℂ) • eqnInProof fun j => l (.inl j) := by
        funext j; simp [coeffEqConstantCoeff, eqnInProof]; ring
      have e2 : coeffIdentity_3 y = coeffIdentity_3 (fun i => y i - l i * (2 * M)) - (2 * M : ℂ) • eqnInProof fun j => -l (.inr j) := by
        funext j; simp [coeffIdentity_3, eqnInProof]; ring
      rw [finSumFinEquivInProof, finSumFinEquivInProof, e1, e2, mulVec_sub, mulVec_smul]; abel
    exact ⟨_, funext fun c => by
      rw [e, expInProof_9, SchemeSettingImpl.addEqExp_8 hM hτ.1, SchemeSettingImpl.addIdentity_319 hM hτ.1]; rfl⟩
  have hzcImpl : Continuous (finSumFinEquivInProof τ) := by unfold finSumFinEquivInProof coeffEqConstantCoeff coeffIdentity_3; fun_prop
  generalize expInProof_9 M τ = φ at *
  have hd : Differentiable ℂ φ := hs.differentiable one_ne_zero
  have hcd : Differentiable ℂ (ValuationSubringIntComputablePred.coneImpl φ) := by unfold ValuationSubringIntComputablePred.coneImpl; fun_prop
  have hclImpl : IsClosed (Set.range (ValuationSubringIntComputablePred.coneImpl φ)) := by
    haveI : CompactSpace (Set.Icc (0 : idealMvPowerSeries_2 g → ℝ) fun _ => 2 * M) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hc := hd.continuous
    have := isClosedMap_fst_of_compactSpace (X := CharZeroDerivationRankGermData g M → ℂ)
      {p : (CharZeroDerivationRankGermData g M → ℂ) × Set.Icc (0 : idealMvPowerSeries_2 g → ℝ) fun _ => 2 * M |
        ∀ a b, φ (finSumFinEquivInProof τ p.2) a * p.1 b = φ (finSumFinEquivInProof τ p.2) b * p.1 a}
      (by simp only [Set.setOf_forall]
          exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (by fun_prop) (by fun_prop))
    convert this using 1
    ext w
    constructor
    · rintro ⟨⟨s, z⟩, rfl⟩
      obtain ⟨y, hy, κ, e⟩ := hper z
      exact ⟨(_, ⟨y, hy⟩), fun a b => by simp only [ValuationSubringIntComputablePred.coneImpl, e, Pi.smul_apply, smul_eq_mul]; ring, rfl⟩
    · rintro ⟨⟨w, y⟩, hp, rfl⟩
      obtain ⟨a, ha⟩ := Function.ne_iff.1 (hNeInProof (finSumFinEquivInProof τ y))
      exact ⟨(_, _), (ValuationSubringIntComputablePred.xIdentity_122 ha (hp a)).symm⟩
  have hmem : ∀ P, P ∈ vanishingIdeal ℂ (Set.range (ValuationSubringIntComputablePred.coneImpl φ)) ↔ ∀ q, eval (ValuationSubringIntComputablePred.coneImpl φ q) P = 0 := fun P =>
    ⟨fun h q => h _ ⟨q, rfl⟩, by rintro h _ ⟨q, rfl⟩; exact h q⟩
  generalize hP : vanishingIdeal ℂ (Set.range (ValuationSubringIntComputablePred.coneImpl φ)) = P at hmem
  haveI hprime : P.IsPrime := ⟨fun h1 => by simpa using (hmem 1).1 (h1 ▸ Submodule.mem_top) 0, fun {p q} hpq => by
    by_contra hc
    rw [not_or, hmem, hmem, not_forall, not_forall] at hc
    obtain ⟨w, hw⟩ := ValuationSubringIntComputablePred.prodNeZero_5 Finset.univ (fun (b : Bool) w => eval (ValuationSubringIntComputablePred.coneImpl φ w) (cond b p q))
      (fun b => by
        have := (ValuationSubringIntComputablePred.differentiableGtMvPolynomial (cond b p q)).comp hcd
        exact this) (by rintro (_ | _); exacts [hc.2, hc.1])
    exact hw (by simpa using (hmem _).1 hpq w)⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 hx
  obtain ⟨q, e⟩ := hF _ P (X c₀) (g + 1) _ hprime hP
    (fun q => by
      by_contra hc
      push Not at hc
      have hi : AlgebraicIndependent ℂ fun i => Ideal.Quotient.mkₐ ℂ P (q i) := by
        rw [algebraicIndependent_iff]
        intro R hR
        by_contra hR0Impl
        refine hc R hR0Impl (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
        rw [← comp_aeval] at hR
        exact hR
      haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c)))
          (MvPolynomial (CharZeroDerivationRankGermData g M) ℂ ⧸ P) := ⟨fun d => by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ P d
        refine isAlgebraic_algebraMap (⟨_, ?_⟩ : Algebra.adjoin ℂ (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c)))
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨f, (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ ℂ P)) f).symm⟩⟩
      haveI : FaithfulSMul ℂ (MvPolynomial (CharZeroDerivationRankGermData g M) ℂ ⧸ P) :=
        (faithfulSMul_iff_algebraMap_injective _ _).2 hi.algebraMap_injective
      obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := ℂ)
        (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c))
      have hle : Cardinal.mk (Option (Option (Fin g))) ≤ Cardinal.mk t := by
        rw [hb.cardinalMk_eq_trdeg]
        exact le_trans (by simp) hi.cardinalMk_le_trdeg
      obtain ⟨ι⟩ := (Cardinal.le_def _ _).1 hle
      choose j hj using fun o => ht (ι o).2
      obtain ⟨R, intermediateFieldFrame, hLinearMapFunLeft, ConstAlgebraMapMemCondition⟩ := hrel (LinearMap.funLeft ℂ ℂ j)
      refine intermediateFieldFrame (algebraicIndependent_iff.1 (hb.1.comp ι ι.injective) R ?_)
      rw [show (Subtype.val ∘ ι) = fun o => Ideal.Quotient.mkₐ ℂ P (X (j o)) from funext fun o => (hj o).symm,
        ← comp_aeval]
      refine Ideal.Quotient.eq_zero_iff_mem.2 ((hmem _).2 fun w => ?_)
      have := ValuationSubringIntComputablePred.evalIdentity_86 hLinearMapFunLeft w.1 (LinearMap.funLeft ℂ ℂ j (φ w.2))
      rw [ConstAlgebraMapMemCondition, mul_zero] at this
      rw [← this]
      change eval (ValuationSubringIntComputablePred.coneImpl φ w) (aeval (fun o => X (j o)) R) = _
      rw [show aeval (fun o => X (j o)) R = rename j R from DFunLike.congr_fun (rename_eq_aeval j).symm R,
        eval_rename]
      rfl)
    (fun w hw _ => hclImpl.closure_subset hw)
    (by
      rintro _ ⟨q, rfl⟩ h0
      have hq : q.1 ≠ 0 := fun e => h0 (by simp [ValuationSubringIntComputablePred.coneImpl, e])
      let e : (Fin (g + 1) → ℂ) ≃L[ℂ] ℂ × (Fin g → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
      have h3 := (hasFDerivAt_fst (𝕜 := ℂ) (p := q)).smul ((hd q.2).hasFDerivAt.comp q hasFDerivAt_snd)
      have h4 : HasFDerivAt (fun w => q + e w) (e : (Fin (g + 1) → ℂ) →L[ℂ] ℂ × (Fin g → ℂ)) 0 :=
        e.hasFDerivAt.const_add q
      have h5 := HasFDerivAt.comp (g := ValuationSubringIntComputablePred.coneImpl φ) 0 (by rw [map_zero, add_zero]; exact h3) h4
      refine ⟨ValuationSubringIntComputablePred.coneImpl φ ∘ fun w => q + e w, 1, one_pos, by simp,
        (hcd.comp (e.differentiable.const_add q)).differentiableOn, ?_, fun w _ => ⟨_, rfl⟩⟩
      rw [h5.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hvImpl => ?_
      have hv' : (e v).1 • φ q.2 + fderiv ℂ φ q.2 (q.1 • (e v).2) = 0 := by
        rw [map_smul, add_comm]
        simpa using hvImpl
      obtain ⟨e1, e2⟩ := zeroLocusInProof _ _ _ hv'
      exact e.map_eq_zero_iff.1 (Prod.ext e1 ((smul_eq_zero.1 e2).resolve_left hq)))
    x (fun p hp => by
      show eval x p = 0
      rw [← sum_homogeneousComponent p, map_sum]
      exact Finset.sum_eq_zero fun k _ => h k _ (homogeneousComponent_isHomogeneous k p) fun z =>
        SchemeSettingImpl.evalEqAlgebraMap_2 p _ (fun s => by simpa only [ValuationSubringIntComputablePred.coneImpl] using (hmem p).1 hp (s, z)) k)
    (by simpa using hc₀)
  exact ⟨q.1, q.2, e.symm⟩

theorem cmpUnit (hF : IdealMvPolynomialCondition_4) : IdealMvPolynomialCondition_3 := by
  intro g M hM h2 τ hτ
  haveI : NeZero M := ⟨hM.ne'⟩
  have e := coeffIdentityIdentity_4 (M := M) hτ.1
  refine ⟨fun y h0 => ?_, fun y y' ⟨s, hs, mvPolynomialSubring⟩ => ?_, fun y η s hd => ?_, fun x hx h => ?_⟩
  · have := e y
    rw [h0, map_zero] at this
    exact HomBindEvenIffTwoDvdTheory.zIdentityNeIff g M τ _ hM h2 hτ ((smul_eq_zero.1 this.symm).resolve_left (valueNeZero _))
  · have h1 := congrArg toHasDerivAtCondition mvPolynomialSubring
    rw [map_smul, e, e, ← eq_inv_smul_iff₀ (valueNeZero _), smul_smul, smul_smul] at h1
    obtain ⟨p, q, h3⟩ := hpropHM HomBindEvenIffTwoDvdTheory.hpropInlIdentity
      HomBindEvenIffTwoDvdTheory.zIdentityNeIff g M τ _ _ hM h2 hτ
      ⟨_, mul_ne_zero (mul_ne_zero (inv_ne_zero (valueNeZero _)) hs) (valueNeZero _), h1⟩
    refine ⟨Sum.elim q (-p), xEqY_37 hτ ?_⟩
    rw [h3, addIdentity_343]
    congr 1
    funext j
    simp [finSumFinEquivInProof, coeffEqConstantCoeff, coeffIdentity_3, toAffinePoint_3, mulVec, dotProduct, Finset.mul_sum, mul_add, add_comm, mul_left_comm]
  · obtain ⟨hs, zeroLocusInProof⟩ := sIdentity_64 hM h2 hτ
    have d0 : HasDerivAt (fun t : ℂ => finSumFinEquivInProof τ y + t • finSumFinEquivInProof τ η) (finSumFinEquivInProof τ η) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (finSumFinEquivInProof τ η)).const_add (finSumFinEquivInProof τ y)
    have d1 := HasFDerivAt.comp_hasDerivAt (l := expInProof_9 M τ) (0 : ℂ)
      (by rw [zero_smul, add_zero]; exact (hs.differentiable one_ne_zero (finSumFinEquivInProof τ y)).hasFDerivAt) d0
    have d2 : DifferentiableAt ℂ (fun t : ℂ => ex (-((coeffIdentity_3 y + t • coeffIdentity_3 η) ⬝ᵥ (finSumFinEquivInProof τ y + t • finSumFinEquivInProof τ η)) / 2)) 0 := by
      unfold ex dotProduct; fun_prop
    obtain ⟨κ, d3⟩ : ∃ κ, HasDerivAt (fun t : ℂ => ex (-((coeffIdentity_3 y + t • coeffIdentity_3 η) ⬝ᵥ (finSumFinEquivInProof τ y + t • finSumFinEquivInProof τ η)) / 2)) κ 0 :=
      ⟨_, d2.hasDerivAt⟩
    refine yEqZero_14 hτ ((smul_eq_zero.1 (zeroLocusInProof (finSumFinEquivInProof τ y) (κ - s * ex (-(coeffIdentity_3 y ⬝ᵥ finSumFinEquivInProof τ y) / 2))
      (ex (-(coeffIdentity_3 y ⬝ᵥ finSumFinEquivInProof τ y) / 2) • finSumFinEquivInProof τ η) (funext fun c => ?_)).2).resolve_left (valueNeZero _))
    obtain ⟨i, rfl⟩ := subMemSubmodule.surjective c
    have mulLePow := ((d3.mul (hasDerivAt_pi.1 d1 (subMemSubmodule i))).const_mul (subringIdentity i)).comp_ofReal (z := 0)
    have e1 : ∀ w, ringHomBound M τ w i = subringIdentity i * (ex (-(coeffIdentity_3 w ⬝ᵥ finSumFinEquivInProof τ w) / 2) * expInProof_9 M τ (finSumFinEquivInProof τ w) (subMemSubmodule i)) :=
      fun w => by rw [← SchemeSettingImpl.subringIdentityIdentity_25 (ringHomBound M τ w), e]; rfl
    have valuationIdentity_8 := hd i
    simp only [e1, coeffIdentityIdentity_2, coeffIdentityIdentity, addIdentity_343, mulVecSmulSmulSubEq] at valuationIdentity_8
    have valueEqZero_18 := valuationIdentity_8.unique mulLePow
    simp only [Function.comp_apply, zero_smul, add_zero] at valueEqZero_18
    refine mul_left_cancel₀ (SchemeSettingImpl.subringIdentityNeZero i) ?_
    simp only [map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -valueEqZero_18
  · obtain ⟨s, z, h1⟩ := existsSIdentitySchemeSetting hF hM h2 hτ (toHasDerivAtCondition x) (fun h0 => hx (SchemeSettingImpl.injectiveInProof_60 (by rw [h0, map_zero])))
      fun k P hP hvImpl => by
        obtain ⟨Q, hQ, eQImpl⟩ := ValuationSubringIntComputablePred.isFormGtEval hP (toHasDerivAtCondition (g := g) (M := M))
        refine (eQImpl x).trans (h k Q hQ fun y => (eQImpl _).symm.trans ?_)
        show eval (toHasDerivAtCondition (ringHomBound M τ y)) P = 0
        rw [e, ValuationSubringIntComputablePred.evalIdentity_86 hP, hvImpl, mul_zero]
    obtain ⟨y, rfl⟩ := zIdentity_36 hτ z
    have h3 : x = (s / ex (-(coeffIdentity_3 y ⬝ᵥ finSumFinEquivInProof τ y) / 2)) • ringHomBound M τ y :=
      SchemeSettingImpl.injectiveInProof_60 (by rw [map_smul, e, smul_smul, div_mul_cancel₀ _ (valueNeZero _), h1])
    exact ⟨y, _, fun h0 => hx (by rw [h3, h0, zero_smul]), h3⟩

end OptimalSubvarieties.B
