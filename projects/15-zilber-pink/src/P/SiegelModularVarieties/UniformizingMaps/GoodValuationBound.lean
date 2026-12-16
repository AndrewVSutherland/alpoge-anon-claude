import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.GoodPairIdentity
import P.SiegelModularVarieties.EtaleCoordinates.PolynomialMvPolynomialCondition2Congr
import P.SiegelModularVarieties.UniformizingMaps.MatrixSubalgebraSubmoduleSymDataField
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem normLeElimCard {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒰 : Finset κ} {c₀ : κ} (hc : c₀ ∈ 𝒰) {T : A}
    (hT : T ∈ elimCard_4 X θ 𝒰) : ‖θ T‖ ≤ (2 + ‖elimCard_2 θ c₀ 𝒰 T‖) * ‖θ T c₀‖ ∧
      ∀ k ∈ 𝒰, ‖θ T‖ ≤ (2 + ‖elimCard_2 θ c₀ 𝒰 T‖) ^ (𝒰.card + 1) * ‖θ T k‖ := by
  classical
  set R := 2 + ‖elimCard_2 θ c₀ 𝒰 T‖ with hR
  have hR0Impl : 0 < R := by positivity
  have h0 : 0 < ‖θ T c₀‖ := norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 hT.2 c₀ hc)
  have hle : ∀ j, ‖elimCard_2 θ c₀ 𝒰 T j‖ ≤ R := fun j => (norm_le_pi_norm _ j).trans (by linarith)
  have h1 : ∀ k, ‖θ T k‖ ≤ R * ‖θ T c₀‖ := fun k => by
    have := hle (some k)
    rwa [show elimCard_2 θ c₀ 𝒰 T (some k) = θ T k / θ T c₀ from rfl, norm_div, div_le_iff₀ h0] at this
  have h2 : ‖θ T‖ ≤ R * ‖θ T c₀‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 h1
  refine ⟨h2, fun k hk => h2.trans ?_⟩
  have h3 := hle none
  rw [show elimCard_2 θ c₀ 𝒰 T none = θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k from rfl, norm_div,
    div_le_iff₀ (norm_pos_iff.2 hT.2), norm_pow, norm_prod, ← Finset.mul_prod_erase _ _ hk] at h3
  have h4 : ∏ j ∈ 𝒰.erase k, ‖θ T j‖ ≤ (R * ‖θ T c₀‖) ^ (𝒰.erase k).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h1 j
  rw [← Finset.card_erase_add_one hk] at h3 ⊢
  set n := (𝒰.erase k).card
  have h5 : ‖θ T c₀‖ ^ n * ‖θ T c₀‖ ≤ ‖θ T c₀‖ ^ n * (R ^ (n + 1) * ‖θ T k‖) := by
    calc _ = ‖θ T c₀‖ ^ (n + 1) := (pow_succ _ _).symm
      _ ≤ R * (‖θ T k‖ * (R * ‖θ T c₀‖) ^ n) := h3.trans (by gcongr)
      _ = _ := by rw [mul_pow]; ring
  rw [pow_succ' R (n + 1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h5 (pow_pos h0 n)) hR0Impl.le

theorem lamInProof_47 {G : ℕ} {m : Type} [Fintype m] {U : IooCarrierCondition G m} {φ : submoduleInProof_9 G → ℂ} (C : ℝ) (n : ℕ) (hC : 0 ≤ C)
    (h : ∀ v ∈ U.Ω, ‖φ v‖ ≤ C * (2 + ‖U.x v‖) ^ n) : lamInProof U φ := by
  rintro β ⟨-, hm, C', hC'⟩
  refine ⟨C * (2 + |C'|) ^ n + n * |C'|, fun u _ hu => ?_⟩
  have hu' : u ∈ HsInProof := lt_of_lt_of_le one_pos hu
  have ha := abs_nonneg C'
  have he : 1 ≤ Real.exp (|C'| * u.im) := Real.one_le_exp (by positivity)
  have h1 : 2 + ‖U.x (β u)‖ ≤ (2 + |C'|) * Real.exp (|C'| * u.im) := by
    have : C' * Real.exp (C' * u.im) ≤ |C'| * Real.exp (|C'| * u.im) :=
      mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)))
        (Real.exp_pos _).le ha
    nlinarith [hC' u hu']
  calc ‖φ (β u)‖ ≤ C * ((2 + |C'|) * Real.exp (|C'| * u.im)) ^ n := (h _ (hm hu')).trans (by gcongr)
    _ = C * (2 + |C'|) ^ n * Real.exp (n * |C'| * u.im) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, mul_assoc]
    _ ≤ _ := by
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left (by positivity)

theorem pairIdentityValuationBound_2 : InlInrCondition_6 := by
  intro submoduleInProof_8 n0 differentiableAtGtFderiv pairIdentity_2 valuationBound mulNotMemNonunits isAlgebraicInProof_11 elimIsOpen evalIdentity_18 g r M c 𝒯 hG f e N C hd hinv hgr
  refine ⟨{Φ ∈ F.isHomogeneousIdentity (co M) | ∀ T ∈ detEqUniv g r, f T = 0 → Φ T = 0}, fun _ h => h.1, Set.ext fun powerSeries =>
    ⟨fun h => ⟨h.1, fun Φ hΦ => hΦ.2 _ h.1 h.2⟩, fun h => ⟨h.1, by_contra fun hf => ?_⟩⟩⟩
  obtain ⟨hT0Impl, hallImpl⟩ := h
  obtain ⟨𝒰, hbig, h𝒰⟩ := containsSpecialLinearIff ((submoduleInProof_8 g r M c 𝒯 hG).off powerSeries hT0Impl)
  obtain ⟨c₀, hc₀⟩ := hbig.2 none
  obtain ⟨U, ⟨-, mvPowerSeriesPderiv, hx⟩, hU, hZImpl⟩ := (mulNotMemNonunits g r M c 𝒯 hG).2 𝒰 hbig _ hc₀
  have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ elimCard_4 (detEqUniv g r) (co M) 𝒰 := fun v => by rw [mvPowerSeriesPderiv]; rfl
  have hxp : ∀ v, U.x v = elimCard_2 (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  have hSqrtEqMulNonneg_3 : powerSeries ∈ elimCard_4 (detEqUniv g r) (co M) 𝒰 := ⟨hT0Impl, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have hcrImpl : ∀ T ∈ elimCard_4 (detEqUniv g r) (co M) 𝒰, isTranscendenceBasisEqTrdeg T ∈ U.Ω := fun T h => by rwa [hO, symIdentity_2 h.1.1]
  have hNeInProof : ∀ v ∈ U.Ω, co M (sym v) (none, c₀) ≠ 0 := fun v hvImpl => Finset.prod_ne_zero_iff.1 ((hO v).1 hvImpl).2 _ hc₀
  obtain ⟨P, hP⟩ := hZImpl ⟨_, hcrImpl _ hSqrtEqMulNonneg_3⟩
  obtain ⟨k, hk⟩ := (mulNotMemNonunits g r M c 𝒯 hG).1 (none, c₀) (isTranscendenceBasisEqTrdeg powerSeries) (hU.mem _ (hcrImpl _ hSqrtEqMulNonneg_3)) (hNeInProof _ (hcrImpl _ hSqrtEqMulNonneg_3))
  have hk' : Function.Injective (fderiv ℂ (fun y p => U.x y (some (k p))) (isTranscendenceBasisEqTrdeg powerSeries)) := by rw [hx]; exact hk
  obtain ⟨hopImpl, -, 𝓗, hH, -, -, hcoImpl, -⟩ := valuationBound g r
  let φ : submoduleInProof_9 (g + r) → ℂ := fun v => f (sym v) / co M (sym v) (none, c₀) ^ e
  have sumSubtypeAddSumSubtype_2 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v' = U.x v → φ v' = φ v := fun v hvImpl v' hv' h => by
    have h1 := hNeInProof v hvImpl
    have h2 := hNeInProof v' hv'
    have := hinv _ (hU.mem v hvImpl) _ (hU.mem v' hv') (co M (sym v') (none, c₀) / co M (sym v) (none, c₀))
      (funext fun j => by
        have h3 : co M (sym v') j / _ = co M (sym v) j / _ := congrFun ((hxp v').symm.trans (h.trans (hxp v))) (some j)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← h3, div_mul_cancel₀ _ h2])
    simp only [φ, this, div_pow]
    field_simp
  have hAnalyticOnNhdEqHdiff := differentiableAtGtFderiv _ (fun v => f (sym v)) _ hopImpl (DifferentiableOn.comp (f := fun v i j => sym v i j) hd
    (fun v _ => (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      (analyticAtGtSym analyticAt_id i j).differentiableAt).differentiableWithinAt) fun v hvImpl => hvImpl)
  have hφ : AnalyticOnNhd ℂ φ U.Ω := fun v hvImpl => (hAnalyticOnNhdEqHdiff v (hU.mem v hvImpl)).div
    ((((hH _).1 (hcoImpl M _)).1 v (hU.mem v hvImpl)).pow e) (pow_ne_zero _ (hNeInProof v hvImpl))
  have primeFactorsInProof_6 : lamInProof U φ := lamInProof_47 |C| ((𝒰.card + 1) * 4 ^ g * N + e) (abs_nonneg _) fun v hvImpl => by
    obtain ⟨h1, h2⟩ := normLeElimCard hc₀ ((hO v).1 hvImpl)
    rw [← hxp] at h1 h2
    obtain ⟨T, hT, hT'⟩ := hbig.1
    set R := 2 + ‖U.x v‖ with hR
    have hR2Impl : 2 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
    have h3 := hgr _ (hU.mem v hvImpl) T hT (R ^ ((𝒰.card + 1) * 4 ^ g))
      (hR2Impl.trans (le_self_pow₀ (by linarith) (by positivity))) (by
        rw [pow_mul, ← hG.base.card T hT, norm_prod, ← Finset.prod_const, ← Finset.prod_const,
          ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => h2 _ (hT' j hj)) (fun o => by
        obtain ⟨j, hj⟩ := hbig.2 o
        exact (h2 _ hj).trans (mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ (by positivity)))
          (norm_le_pi_norm (fun c => co M (sym v) (o, c)) j) (norm_nonneg _) (by positivity)))
    simp only [φ]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (hNeInProof v hvImpl)) e), pow_add, pow_mul R _ N,
      ← mul_assoc, mul_assoc _ (R ^ e), ← mul_pow]
    exact h3.trans (by gcongr; exact le_abs_self _)
  obtain ⟨halg, algebraMapSubscheme⟩ := isAlgebraicInProof_11 _ _ U P (fun p => some (k p)) hP hU.conn
  have hInjectiveEqMvPolynomial : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (submoduleInProof_13 γ v) = φ v := fun γ hγ v hvImpl =>
    sumSubtypeAddSumSubtype_2 v hvImpl _ (U.intermediateFieldAlgebraicNumbers γ hγ v hvImpl).1 (U.intermediateFieldAlgebraicNumbers γ hγ v hvImpl).2
  obtain ⟨U', -, isSymmInProof_34, hx'⟩ := elimIsOpen _ _ Unit U (fun _ => 1) (fun v _ => φ v) analyticOnNhd_const
    (fun v hvImpl => analyticAt_pi_iff.2 fun _ => hφ v hvImpl.1) fun γ hγ v hvImpl _ => ⟨rfl, funext fun _ => hInjectiveEqMvPolynomial γ hγ v hvImpl⟩
  have hSym_2 : U'.Ω = U.Ω := by rw [isSymmInProof_34]; simp
  obtain ⟨P', -, hP'⟩ := evalIdentity_18 _ _ U' (fun p => .inl (some (k p))) (hSym_2 ▸ hU.conn)
    ⟨isTranscendenceBasisEqTrdeg powerSeries, hSym_2 ▸ hcrImpl _ hSqrtEqMulNonneg_3, by rw [hx']; exact hk'⟩ (by
      rw [hSym_2, hx']
      rintro (j | _ | j)
      · exact halg j
      · exact ((n0 _ _ U.Ω _).2.1 1).congr fun _ _ => by simp
      · exact algebraMapSubscheme _ (hcrImpl _ hSqrtEqMulNonneg_3) hk' φ hφ hInjectiveEqMvPolynomial primeFactorsInProof_6)
  rw [hSym_2, hx'] at hP'
  let ζ : Option Unit → ℂ := fun o => o.elim 1⁻¹ fun _ => 0
  have hz : Sum.elim (U.x (isTranscendenceBasisEqTrdeg powerSeries)) ζ ∉ MvPolynomial.zeroLocus ℂ P' := by
    rw [hP']
    rintro ⟨v, hvImpl, h⟩
    have h1 : φ v = 0 := congrFun h (.inr (some ()))
    rw [sumSubtypeAddSumSubtype_2 _ (hcrImpl _ hSqrtEqMulNonneg_3) v hvImpl (funext fun j => congrFun h (.inl j))] at h1
    simp only [φ, symIdentity_2 hT0Impl.1] at h1
    exact div_ne_zero hf (pow_ne_zero _ ((h𝒰 _).1 hc₀)) h1
  obtain ⟨Q, hQ, hAevalGtElim⟩ : ∃ Q ∈ P', MvPolynomial.aeval (Sum.elim (U.x (isTranscendenceBasisEqTrdeg powerSeries)) ζ) Q ≠ 0 := by
    by_contra h
    exact hz fun Q hQ => by_contra fun h1 => h ⟨Q, hQ, h1⟩
  have hq : ∀ y, MvPolynomial.eval y (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun o => MvPolynomial.C (ζ o)) Q) =
      MvPolynomial.aeval (Sum.elim y ζ) Q := fun y => by
    rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext j
    rcases j with j | j <;> simp
  obtain ⟨Φ, hΦ, mvPowerSeriesConstantCoeff_4⟩ := (pairIdentity_2 _ _ (detEqUniv g r) (co M) 𝒰 _ hc₀).1
    (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun o => MvPolynomial.C (ζ o)) Q)
  refine (mvPowerSeriesConstantCoeff_4 powerSeries hT0Impl).2 ⟨hSqrtEqMulNonneg_3, by rwa [hq, ← symIdentity_2 hT0Impl.1, ← hxp]⟩ (hallImpl Φ ⟨hΦ, fun T hT h0 => by_contra fun h1 => ?_⟩)
  obtain ⟨h2, h3⟩ := (mvPowerSeriesConstantCoeff_4 T hT).1 h1
  rw [hq, ← symIdentity_2 hT.1, ← hxp] at h3
  refine h3 ((hP' ▸ ⟨isTranscendenceBasisEqTrdeg T, hcrImpl T h2, ?_⟩ : _ ∈ MvPolynomial.zeroLocus ℂ P') Q hQ)
  simp only [φ, symIdentity_2 hT.1, h0, zero_div]
  rfl

theorem spanBoundIdentity {g r : ℕ} (M : ℕ) (T : Pt (g + r)) (c : toLexInProof g M) : co M T (none, c) = spanBound M (rankLeMinpoly T) c := by
  unfold co linearIndependentEqInl spanBound polynomialMvPolynomial
  refine tsum_congr fun n => ?_
  simp [dotProduct, mulVec, Fin.sum_univ_add, rankLeMinpoly]

theorem goodValuationBound : SymConditionCondition_2 := by
  intro good _ submoduleInProof_8 coreInProof_12 valuationBound mulNotMemNonunits goodSubmodule_3 goodSubmodule weightInProof goodSubmodule_4 equivFinMatrix evalIdentity_18 g
  classical
  obtain ⟨M₀, hM0Impl, hlev⟩ := good g
  refine ⟨M₀, hM0Impl, fun M hM hd r c₀ => ⟨M * M, Nat.mul_pos hM hM, dvd_mul_right _ _, ?_⟩⟩
  obtain ⟨c, 𝒯, hG⟩ := hlev M hM hd
  obtain ⟨c', finiteSet, hG'⟩ := hlev (M * M) (Nat.mul_pos hM hM) (hd.mul_right M)
  have hMBound_9 : 2 ∣ M := (show 2 ∣ 4 by norm_num).trans hG.maxIdentity.2.1
  let up : elimAddCases g r M → elimAddCases g r (M * M) := fun k => (k.1, fun i => ⟨k.2 i * M, Nat.mul_lt_mul_of_pos_right (k.2 i).2 hM⟩)
  have hupImpl : ∀ T k, co (M * M) T (up k) = co M T k := fun T k => by
    have : ∀ n : ℕ, ((n * M : ℕ) : ℚ) / ((M * M : ℕ) : ℚ) = (n : ℚ) / M := fun n => by
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hM.ne')]
    simp only [co, up, this]
  obtain ⟨-, -, 𝓗, hH, -, -, hcoImpl, hpure⟩ := valuationBound g r
  let Ok : Finset (elimAddCases g r (M * M)) × (matrixInProof_34 (g + r) → elimAddCases g r M) × toLexInProof g M × (Fin g → toLexInProof g M) × (Fin r → toLexInProof g M) →
      submoduleInProof_9 (g + r) → Prop := fun i v => (ContainsSpecialLinearImpl finiteSet i.1 ∧ up c₀ ∈ i.1 ∧ up (none, i.2.2.1) ∈ i.1) ∧
    sym v ∈ elimCard_4 (detEqUniv g r) (co (M * M)) i.1 ∧ (addCasesSym M i.2.2.1 i.2.2.2.1 i.2.2.2.2 v).det ≠ 0 ∧
      Function.Injective (fderiv ℂ (fun y p => F.totalDegreeEqAeval (co M) c₀ (sym y) (i.2.1 p)) v)
  have key : ∀ i : {i // ∃ v, Ok i v}, ∃ X : MatrixIsOpenConvexIsConnectedData g r M (M * M) c₀, ∀ v, Ok i.1 v → v ∈ X.U.Ω := by
    rintro ⟨⟨𝒰, f, θ, y, k⟩, v1, ⟨hbig, hc₀, hθ⟩, hv1⟩
    obtain ⟨U, hIdealEqTop_4, hU, hZImpl⟩ := (mulNotMemNonunits g r _ c' finiteSet hG').2 𝒰 hbig _ hc₀
    obtain ⟨𝓜, hmodImpl, hinv, primeFactorsInProof_6, hM'⟩ := goodSubmodule_3 g r _ c' finiteSet hG' 𝒰 hbig _ hc₀ U hIdealEqTop_4 hU
    obtain ⟨hΓ, mvPowerSeriesPderiv, hx⟩ := hIdealEqTop_4
    have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ elimCard_4 (detEqUniv g r) (co (M * M)) 𝒰 := fun v => by rw [mvPowerSeriesPderiv]; rfl
    have hxr : ∀ v j, U.x v (some (up j)) = F.totalDegreeEqAeval (co M) c₀ (sym v) j := fun v j => by
      rw [hx]
      simp only [elimCard_2, Option.elim, F.totalDegreeEqAeval, hupImpl]
    have hNeInProof : ∀ v ∈ U.Ω, ∀ j, up j ∈ 𝒰 → co M (sym v) j ≠ 0 := fun v hvImpl j hj =>
      hupImpl _ _ ▸ Finset.prod_ne_zero_iff.1 ((hO v).1 hvImpl).2 _ hj
    have hValuePos_26 : ∀ v ∈ U.Ω, spanBound M (rankLeMinpoly (sym v)) θ ≠ 0 := fun v hvImpl => spanBoundIdentity M _ θ ▸ hNeInProof v hvImpl _ hθ
    obtain ⟨P, hP⟩ := hZImpl ⟨v1, (hO _).2 hv1.1⟩
    have hOrderOfEqP := hM' P (fun p => up (f p)) hP ⟨v1, (hO _).2 hv1.1, by simpa only [hxr] using hv1.2.2⟩
    have hIsIntegralEqPolynomial_2 := hinv _ hθ
    simp only [hupImpl] at hIsIntegralEqPolynomial_2
    obtain ⟨hPowEqMatrix, -, n, hn, hw⟩ := weightInProof g r M _ c' finiteSet hG' hM hMBound_9 (by rw [sq]) θ y k
    obtain ⟨δ, hδ, hAlgOfSizeIdentity_3, hValueNonneg, hC⟩ := goodSubmodule_4 _ _ U _ 𝓜 hOrderOfEqP (addCasesSym M θ y k) (fun v => (co M (sym v) (none, θ))⁻¹ ^ (2 * n)) n hn
      (fun a b => by
        refine Fin.addCases (fun b => ?_) (fun i => ?_) b
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) a
          · have h1 := hmodImpl _ ((hH _).1 (hpure _ ((coreInProof_12 g fun i => ((y b i : ℕ) : ℚ) / M).2 j)))
            have h2 : ∀ v : submoduleInProof_9 (g + r), sym (isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym v))) = rankLeMinpoly (sym v) := fun v =>
              symIdentity_2 (by rw [rankLeMinpoly, transpose_submatrix, symIdentity_13])
            simp only [h2, Rat.cast_div, Rat.cast_natCast] at h1
            simp only [addCasesSym, of_apply, Fin.addCases_left, ← spanBoundIdentity, div_eq_mul_inv (inrSubmodule _ _ _)]
            exact 𝓜.mul_mem h1 hIsIntegralEqPolynomial_2
          · simp only [addCasesSym, of_apply, Fin.addCases_left, Fin.addCases_right]
            exact algebraMapMemConstMem _
        · simp only [addCasesSym, of_apply, Fin.addCases_right]
          exact hOrderOfEqP.aevalEqPolynomial _ (𝓜.mul_mem (hmodImpl _ ((hH _).1 (hcoImpl M _))) hIsIntegralEqPolynomial_2) _)
      (𝓜.pow_mem hIsIntegralEqPolynomial_2 _) (fun γ hγ => by
        obtain ⟨ε, hε, hl⟩ := hPowEqMatrix γ (hΓ ▸ hγ)
        refine ⟨ε, hε, fun v hvImpl => ⟨hl v (hU.mem v hvImpl) (hValuePos_26 v hvImpl), ?_⟩⟩
        have h5 := hw γ (hΓ ▸ hγ) v (hU.mem v hvImpl)
        have h6Impl := U.arrGt_2 γ hγ v hvImpl
        have h7 := hValuePos_26 v hvImpl
        simp only [spanBoundIdentity]
        rw [inv_pow, inv_pow, h5]
        field_simp)
    have hok : ∀ v, Ok (𝒰, f, θ, y, k) v → v ∈ U.Ω ∧ δ v ≠ 0 := fun v h =>
      ⟨(hO _).2 h.2.1, hValueNonneg v ((hO _).2 h.2.1) h.2.2.1 (pow_ne_zero _ (inv_ne_zero (hNeInProof v ((hO _).2 h.2.1) _ hθ)))
        (by simpa only [hxr] using h.2.2.2)⟩
    obtain ⟨h1, h2⟩ := hok v1 ⟨⟨hbig, hc₀, hθ⟩, hv1⟩
    obtain ⟨C, hCf, hSym_7, smoothCurve_4, inclInProof_2, indepInProof_40⟩ := hC v1 h1 h2
    obtain ⟨n', U', C', ι, e1, e2, e3Impl, e4, e5, e6, e7Impl, e8⟩ := equivFinMatrix _ _ U v1 C δ (hOrderOfEqP.analyticAtGtPolynomial δ hδ) smoothCurve_4
      (hCf ▸ (hOrderOfEqP.alg δ hδ hAlgOfSizeIdentity_3).mono C.sub) fun γ hγ v hvImpl => ⟨hAlgOfSizeIdentity_3 γ hγ v (C.sub hvImpl), (indepInProof_40 γ hγ).1 v hvImpl⟩
    have hsub : U'.Ω ⊆ U.Ω := e2 ▸ C.sub
    have hnorm : ∀ v, ‖U.x v‖ ≤ ‖U'.x v‖ := fun v =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => e7Impl v j ▸ norm_le_pi_norm _ _
    have hcon : IsPreconnected U'.Ω := by rw [e2, smoothCurve_4]; exact (primeFactorsInProof_6 δ hδ).2
    have hallImpl : C'.W = U'.Ω := e3Impl.trans e2.symm
    obtain ⟨P', hP'⟩ := evalIdentity_18 _ _ U' C'.f hcon ⟨v1, C'.sub C'.mem, C'.chartImpl v1 C'.mem⟩ (hallImpl ▸ C'.coeffNeEval)
    refine ⟨⟨n', U', v1, C', P', fun j => ι (some (up j)), ⟨e1 ▸ hU.baseVarInProof_4, fun v hvImpl => hU.mem v (hsub hvImpl), ?_,
      fun v hvImpl v' hv' h => e1 ▸ hU.sep v (hsub hvImpl) v' (hsub hv') (funext fun j => by rw [← e7Impl, ← e7Impl, h]), hcon⟩,
      ⟨⟨hallImpl, e4.trans hSym_7⟩, fun γ hγ => ?_, fun i j β hβ => ?_, fun a i j => (e8 a i j).imp fun _ h v _ => h v⟩, hP',
      e1.trans hΓ, fun v hvImpl => ⟨hNeInProof v (hsub hvImpl) _ hc₀, fun j => (e7Impl v _).trans (hxr v j)⟩,
      fun p => ⟨f p, by rw [e6, hCf]; rfl⟩⟩, fun v h => ?_⟩
    · obtain ⟨K, hK⟩ := hU.matrixEqFinitePlace
      refine ⟨|K|, fun v hvImpl i j => (hK v (hsub hvImpl) i j).trans ?_⟩
      have := norm_nonneg (U.x v)
      exact mul_le_mul (le_abs_self _) (Real.log_le_log (by positivity) (by linarith [hnorm v]))
        (Real.log_nonneg (by linarith)) (abs_nonneg _)
    · rw [e5]
      exact (indepInProof_40 γ (e1 ▸ hγ)).2.imp fun ε h => ⟨h.1, fun v hvImpl => h.2 v (hsub hvImpl)⟩
    · rw [e5]
      exact (primeFactorsInProof_6 _ (inclInProof_2 i j)).1 β ⟨hβ.1, fun u hu => hsub (hβ.2.1 hu),
        hβ.2.2.imp fun K hK u hu => (hnorm _).trans (hK u hu)⟩
    · show v ∈ U'.Ω
      rw [e2, smoothCurve_4]
      exact hok v h
  choose X hX using key
  refine ⟨Set.range X, Set.finite_range X, fun v hvImpl h0 => ?_⟩
  obtain ⟨𝒰, hbig, h𝒰⟩ := containsSpecialLinearIff ((submoduleInProof_8 g r _ c' finiteSet hG').off _ hvImpl)
  obtain ⟨f, hf⟩ := (mulNotMemNonunits g r M c 𝒯 hG).1 c₀ v hvImpl h0
  choose k hk using ((submoduleInProof_8 g r M c 𝒯 hG).off _ hvImpl).2
  have h2 : sym (isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym v))) = rankLeMinpoly (sym v) := symIdentity_2 hvImpl.2.1
  obtain ⟨y, hy⟩ := (goodSubmodule g M hM hMBound_9).1 (isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym v))) (by show sym _ ∈ pNeEval g; rw [h2]; exact hvImpl.2)
  rw [h2] at hy
  have hok : Ok (𝒰, f, k none, y, fun i => k (some ⟨(i, i), le_rfl⟩)) v :=
    ⟨⟨hbig, (h𝒰 _).2 (by rwa [hupImpl]), (h𝒰 _).2 (by rw [hupImpl]; exact hk none)⟩,
      ⟨hvImpl, Finset.prod_ne_zero_iff.2 fun j hj => (h𝒰 j).1 hj⟩,
      (weightInProof g r M _ c' finiteSet hG' hM hMBound_9 (by rw [sq]) _ y _).2.1 v hvImpl (spanBoundIdentity M _ _ ▸ hk none) (fun i => hk _) hy, hf⟩
  exact ⟨_, ⟨⟨_, v, hok⟩, rfl⟩, hX _ v hok⟩

end OptimalSubvarieties.UniformizingMaps
