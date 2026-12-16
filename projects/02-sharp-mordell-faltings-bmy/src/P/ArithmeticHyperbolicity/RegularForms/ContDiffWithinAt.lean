import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace contDiffWithinAtInProof

open MvPolynomial Arithmetic.V.SchemeSetting

theorem zIdentity_11 (nonUnitalNonAssocRingLeftDistrib : DerivationValuationCondition) {L K : Type} [Field L] [Field K] [Algebra L K]
    {X : Model L K} {y : Fin (X.M + 1) → L} {b : Fin (X.M + 1)} (hy : AdditiveToMulCondition X y) (hb : y b ≠ 0)
    {r : K} {v v' : L} (h : FramesCondition X r y v) (h' : FramesCondition X r y v') : v = v' := by
  obtain ⟨q, ev, -, hiff⟩ := nonUnitalNonAssocRingLeftDistrib L K X y b hy hb
  obtain ⟨h1, rfl⟩ := (hiff r v).1 h
  obtain ⟨h2, rfl⟩ := (hiff r v').1 h'
  rfl

theorem aevalIdentity_107 {R S : Type} [CommSemiring R] [CommSemiring S] [Algebra R S] {m : ℕ}
    {φ : MvPolynomial (Fin m) R} {e : ℕ} (hφ : φ.IsHomogeneous e) (c : S) (v : Fin m → S) :
    aeval (fun l => c * v l) φ = c ^ e * aeval v φ := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    rw [hφ.degree_eq_sum_deg_support hd]
    exact (Finset.sum_subset (Finset.subset_univ _) (by intro i _ hi; simpa using hi)).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem mvPolynomialIdentity_9 {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} (D : Derivation ℂ K K)
    (u : Fin m → K) (P : MvPolynomial (Fin m) ℂ) :
    D (aeval u P) = ∑ l, aeval u (pderiv l P) * D (u l) := by
  induction P using MvPolynomial.induction_on
  next a => simp
  next p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  next p n hp =>
    have hAevalIdentity_34 : ∀ x, aeval u (if n = x then p else 0) = if n = x then aeval u p else 0 :=
      fun x => by split_ifs <;> simp
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X,
      Pi.single_apply]
    simp [hAevalIdentity_34, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf

theorem hasFDerivAtEqAeval {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (y : Fin m → ℂ) :
    ∃ P' : (Fin m → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y => aeval y P) P' y ∧
      ∀ v, P' v = ∑ l, aeval y (pderiv l P) * v l := by
  induction P using MvPolynomial.induction_on
  next a => exact ⟨0, (hasFDerivAt_const a y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => by simp), by simp⟩
  next p q hp hq =>
    obtain ⟨p', h1, h2⟩ := hp
    obtain ⟨q', h3, h4⟩ := hq
    exact ⟨p' + q', (h1.add h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by simp),
      fun v => by simp [h2, h4, add_mul, Finset.sum_add_distrib]⟩
  next p n hp =>
    obtain ⟨p', h1, h2⟩ := hp
    refine ⟨aeval y p • ContinuousLinearMap.proj n + y n • p', ?_, fun v => ?_⟩
    · exact (h1.fun_mul (hasFDerivAt_apply n y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by simp)
    · have hAevalIdentity_34 : ∀ x, eval y (if n = x then p else 0) = if n = x then eval y p else 0 :=
        fun x => by split_ifs <;> simp
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, h2, pderiv_mul, pderiv_X, Pi.single_apply]
      simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      simp [hAevalIdentity_34, ite_mul]
      ring_nf

theorem aevalGt_12 {m : ℕ} (P : MvPolynomial (Fin m) ℂ) {k : WithTop ℕ∞} :
    ContDiff ℂ k (fun y : Fin m → ℂ => aeval y P) := by
  induction P using MvPolynomial.induction_on
  next a => simpa using contDiff_const (c := a)
  next p q hp hq => simpa using hp.add hq
  next p n hp => simpa using hp.mul (contDiff_apply ℂ ℂ n)


theorem contDiffAtFderiv_2 (nonUnitalNonAssocRingLeftDistrib : DerivationValuationCondition) {K : Type} [Field K] [Algebra ℂ K] {X : Model ℂ K} {n : ℕ}
    {b : Fin (X.M + 1)} {D : Fin n → Derivation ℂ K K} {z : Fin n → K} {U : Set (Fin n → ℂ)}
    {W : Set (Fin (X.M + 1) → ℂ)} {ψ : (Fin n → ℂ) → Fin (X.M + 1) → ℂ} {S : Set (Fin n → ℂ)}
    {r : K} {g : (Fin n → ℂ) → ℂ} (hc : CommGroupTopologicalSpaceOpenData X b D z U W ψ) (hS : IsOpen S) (hSU : S ⊆ U)
    (hvImpl : ∀ w ∈ S, FramesCondition X r (ψ w) (g w)) {finsuppStrictBound : Fin n → ℂ} (hw0 : finsuppStrictBound ∈ S) :
    ContDiffAt ℂ 1 g finsuppStrictBound ∧ ∀ i, FramesCondition X (D i r) (ψ finsuppStrictBound) (fderiv ℂ g finsuppStrictBound (Pi.single i 1)) := by
  obtain ⟨hAddZeroIdentity, hb0Impl, -⟩ := hc.point finsuppStrictBound (hSU hw0)
  obtain ⟨G, H, e, hG, hH, hH0, hr, -⟩ := hvImpl finsuppStrictBound hw0
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → ℂ) → ℂ, F = fun w => aeval (ψ w) G * (aeval (ψ w) H)⁻¹ :=
    ⟨_, rfl⟩
  have hNo : IsOpen (S ∩ ψ ⁻¹' {y | aeval y H ≠ 0}) :=
    (hc.smooth.continuousOn.mono hSU).isOpen_inter_preimage hS
      (isOpen_ne_fun (aevalGt_12 H (k := 0)).continuous continuous_const)
  have hloc : g =ᶠ[nhds finsuppStrictBound] F := by
    filter_upwards [hNo.mem_nhds ⟨hw0, hH0⟩] with w hw
    obtain ⟨hptImpl, hb, -⟩ := hc.point w (hSU hw.1)
    rw [hF]
    exact zIdentity_11 nonUnitalNonAssocRingLeftDistrib hptImpl (by rw [hb]; exact one_ne_zero) (hvImpl w hw.1)
      ⟨G, H, e, hG, hH, hw.2, hr, div_eq_mul_inv _ _⟩
  have differentiableOnInProof_13 : ContDiffAt ℂ 1 ψ finsuppStrictBound := hc.smooth.contDiffAt (hc.isOpen.1.mem_nhds (hSU hw0))
  have hHasFDerivAtEqDifferentiableAt_2 : HasFDerivAt ψ (fderiv ℂ ψ finsuppStrictBound) finsuppStrictBound := (differentiableOnInProof_13.differentiableAt one_ne_zero).hasFDerivAt
  have hFc : ContDiffAt ℂ 1 F finsuppStrictBound := by
    rw [hF]
    exact ((aevalGt_12 G).comp_contDiffAt finsuppStrictBound differentiableOnInProof_13).mul
      (((aevalGt_12 H).comp_contDiffAt finsuppStrictBound differentiableOnInProof_13).inv hH0)
  refine ⟨hFc.congr_of_eventuallyEq hloc, fun i => ?_⟩
  obtain ⟨G', hMulEqLeMulOfPosLeft_2, hHpres_5⟩ := hasFDerivAtEqAeval G (ψ finsuppStrictBound)
  obtain ⟨H', hCompContDiffAt_2, hIsHomogeneous⟩ := hasFDerivAtEqAeval H (ψ finsuppStrictBound)
  have hDetEqMatrix_2 := hMulEqLeMulOfPosLeft_2.comp finsuppStrictBound hHasFDerivAtEqDifferentiableAt_2
  have hCompContDiffAt := hCompContDiffAt_2.comp finsuppStrictBound hHasFDerivAtEqDifferentiableAt_2
  have hinv := (hasFDerivAt_inv hH0).comp finsuppStrictBound hCompContDiffAt
  have finiteDimensionalInProof_43 := hDetEqMatrix_2.fun_mul hinv
  set subRightInProof : Fin (X.M + 1) → ℂ := fderiv ℂ ψ finsuppStrictBound (Pi.single i 1) with hdψ
  have hvalImpl : fderiv ℂ g finsuppStrictBound (Pi.single i 1) =
      (∑ l, aeval (ψ finsuppStrictBound) (pderiv l G) * subRightInProof l) * (aeval (ψ finsuppStrictBound) H)⁻¹ + aeval (ψ finsuppStrictBound) G *
        (-((aeval (ψ finsuppStrictBound) H)⁻¹ ^ 2) * ∑ l, aeval (ψ finsuppStrictBound) (pderiv l H) * subRightInProof l) := by
    have hHasStrictFDerivAtEqBy := finiteDimensionalInProof_43.congr_of_eventuallyEq (f₁ := F) (Filter.Eventually.of_forall fun w => by
      rw [hF]; rfl)
    rw [hloc.fderiv_eq, hHasStrictFDerivAtEqBy.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Function.comp_apply, hHpres_5, hIsHomogeneous, hdψ]
    ring
  obtain ⟨q, ev, -, hiff⟩ := nonUnitalNonAssocRingLeftDistrib ℂ K X (ψ finsuppStrictBound) b hAddZeroIdentity (by rw [hb0Impl]; exact one_ne_zero)
  have hxb := X.x_ne b
  obtain ⟨u, hu⟩ : ∃ u : Fin (X.M + 1) → K, u = fun l => X.x l / X.x b := ⟨_, rfl⟩
  have hxu : (fun l => X.x b * u l) = X.x := by
    funext l; rw [hu]; field_simp
  have hA : aeval X.x G = X.x b ^ e * aeval u G := by
    rw [← aevalIdentity_107 hG, hxu]
  have hB : aeval X.x H = X.x b ^ e * aeval u H := by
    rw [← aevalIdentity_107 hH, hxu]
  have hr' : r = aeval u G * (aeval u H)⁻¹ := by
    rw [hr, hA, hB, mul_div_mul_left _ _ (pow_ne_zero _ hxb), div_eq_mul_inv]
  have hvu : ∀ l, FramesCondition X (u l) (ψ finsuppStrictBound) (ψ finsuppStrictBound l) := fun l =>
    ⟨MvPolynomial.X l, MvPolynomial.X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [hb0Impl],
      by simp [hu], by simp [hb0Impl]⟩
  have hValuationPolynomial : ∀ l, FramesCondition X (D i (u l)) (ψ finsuppStrictBound) (subRightInProof l) := fun l => by
    rw [hu]; exact hc.deriv finsuppStrictBound (hSU hw0) i l
  have hvb : FramesCondition X (aeval u H)⁻¹ (ψ finsuppStrictBound) (aeval (ψ finsuppStrictBound) H)⁻¹ := by
    refine ⟨MvPolynomial.X b ^ e, H, e, by simpa using (isHomogeneous_X ℂ b).pow e, hH, hH0, ?_, ?_⟩
    · rw [map_pow, aeval_X, hB, div_mul_cancel_left₀ (pow_ne_zero _ hxb)]
    · simp [hb0Impl]
  choose hmuImpl hFormallyEtale_2 using fun l => (hiff _ _).1 (hvu l)
  choose hmdImpl hDerivativeEqEvalEval using fun l => (hiff _ _).1 (hValuationPolynomial l)
  obtain ⟨hmb, hEvalIdentityEqAevalAeval⟩ := (hiff _ _).1 hvb
  let submoduleEqM : Fin (X.M + 1) → detLog q := fun l => ⟨u l, hmuImpl l⟩
  let dq : Fin (X.M + 1) → detLog q := fun l => ⟨D i (u l), hmdImpl l⟩
  let mulSumProdUnivTwo : detLog q := ⟨_, hmb⟩
  let E : detLog q := (∑ l, aeval submoduleEqM (pderiv l G) * dq l) * mulSumProdUnivTwo +
    aeval submoduleEqM G * (-(mulSumProdUnivTwo ^ 2) * ∑ l, aeval submoduleEqM (pderiv l H) * dq l)
  have hcoe : ∀ P : MvPolynomial (Fin (X.M + 1)) ℂ, ((aeval submoduleEqM P : detLog q) : K) = aeval u P :=
    fun P => comp_aeval_apply submoduleEqM (detLog q).val P
  have logHeightLeFinrank : ∀ P : MvPolynomial (Fin (X.M + 1)) ℂ, ev (aeval submoduleEqM P) = aeval (ψ finsuppStrictBound) P := by
    intro P; rw [comp_aeval_apply, show (fun l => ev (submoduleEqM l)) = ψ finsuppStrictBound from funext hFormallyEtale_2]
  have hE : D i r = (E : K) := by
    rw [hr', Derivation.leibniz, Derivation.leibniz_inv, mvPolynomialIdentity_9, mvPolynomialIdentity_9]
    simp only [E, smul_eq_mul]
    push_cast [hcoe]
    ring
  refine (hiff _ _).2 ⟨hE ▸ E.2, ?_⟩
  have hsub : (⟨D i r, hE ▸ E.2⟩ : detLog q) = E := Subtype.ext hE
  rw [hsub, hvalImpl]
  simp only [E, map_add, map_mul, map_neg, map_pow, map_sum, logHeightLeFinrank]
  rw [hEvalIdentityEqAevalAeval]
  simp only [dq, hDerivativeEqEvalEval]

end contDiffWithinAtInProof

theorem contDiffWithinAtInProof : ArithmeticCondition_363 := by
  intro nonUnitalNonAssocRingLeftDistrib K _ _ X n b D z U W ψ S r g hc hS hSU hvImpl
  exact ⟨fun w hw => (contDiffWithinAtInProof.contDiffAtFderiv_2 nonUnitalNonAssocRingLeftDistrib hc hS hSU hvImpl hw).1.contDiffWithinAt,
    fun w hw i => (contDiffWithinAtInProof.contDiffAtFderiv_2 nonUnitalNonAssocRingLeftDistrib hc hS hSU hvImpl hw).2 i⟩

end Arithmetic.RegularForms
