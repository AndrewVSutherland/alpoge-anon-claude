module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.RangeConditionCondition
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.ThetaAffineCharts.LamLamBound
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.EqZeroOrPosIsEmpty

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private lemma evalIff_64 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    P ∈ idealMvPolynomial_3 L i τ M ↔ ∀ z, eval₂ i (fun c => expInProof_2 M τ z c) P = 0 := by
  rw [idealMvPolynomial_3, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
    (fun c z => expInProof_2 M τ z c) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
      (fun c z => expInProof_2 M τ z c) P) z = eval₂ i (fun c => expInProof_2 M τ z c) P := h
  rw [Pi.zero_apply, h']

private lemma evalDistinct_8 {L : Type} [Field L] (p : MvPolynomial (Fin g) L) :
    ∃ (H : MvPolynomial (Option (Fin g)) L) (D : ℕ), ∀ (K : Type) [Field K] (φ : L →+* K)
      (u : Option (Fin g) → K), u none ≠ 0 →
        eval₂ φ u H = u none ^ D * eval₂ φ (fun j => u (some j) / u none) p := by
  refine ⟨∑ m ∈ p.support, C (p.coeff m) * X none ^ (p.totalDegree - ∑ j, m j) *
      ∏ j, X (some j) ^ m j, p.totalDegree, fun K _ φ u hu => ?_⟩
  rw [eval₂_eq' φ _ p, Finset.mul_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : ∑ j, m j ≤ p.totalDegree := by
    have := le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_prod, div_pow,
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  field_simp

private lemma singleIdentity_66 {n : ℕ} (T : (Fin n → ℂ) →L[ℂ] ℂ) (v : Fin n → ℂ) :
    T v = ∑ k, v k * T (Pi.single k 1) := by
  conv_lhs => rw [show v = ∑ k, v k • (Pi.single k 1 : Fin n → ℂ) by
    ext j; simp [Pi.single_apply]]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma pEqZero_52 {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hNeInProof : U.Nonempty) (h : ∀ w ∈ U, eval w p = 0) :
    p = 0 := by
  obtain ⟨a, ha⟩ := hNeInProof
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a ha
  have hinf : ∀ j : Fin n, (Metric.ball (a j) ε).Infinite := fun j =>
    infinite_of_mem_nhds (a j) (Metric.ball_mem_nhds (a j) hε)
  refine MvPolynomial.funext_set (fun j => Metric.ball (a j) ε) hinf fun x hx => ?_
  rw [map_zero]
  exact h x (hball (by rwa [ball_pi a hε]))

private lemma continuousGt_22 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (I : Option (Fin g) → CharZeroDerivationRankGermData g M) : Continuous fun z => matrixElim M τ z I := by
  have hA : ∀ c, AnalyticOnNhd ℂ (fun z => expInProof_2 M τ z c) Set.univ :=
    fun c => lamLamBound g M τ hτ c
  unfold matrixElim
  refine Continuous.matrix_det ?_
  refine continuous_pi fun s => continuous_pi fun t => ?_
  cases t with
  | none => simpa using continuousOn_univ.mp (hA (I s)).continuousOn
  | some j =>
    simpa using (continuousOn_univ.mp (hA (I s)).fderiv.continuousOn).clm_apply continuous_const

private lemma pEqZero_26 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (hW : ∃ z, matrixElim M τ z I ≠ 0)
    (p : MvPolynomial (Fin g) ℂ)
    (hp : ∀ z, expInProof_2 M τ z (I none) ≠ 0 →
      eval (fun j => expInProof_2 M τ z (I (some j)) / expInProof_2 M τ z (I none)) p = 0) :
    p = 0 := by
  classical
  have hA : ∀ c, AnalyticOnNhd ℂ (fun z => expInProof_2 M τ z c) Set.univ :=
    fun c => lamLamBound g M τ hτ c
  have hcont : ∀ c, Continuous fun z => expInProof_2 M τ z c :=
    fun c => continuousOn_univ.mp (hA c).continuousOn
  obtain ⟨z0, hz0Impl⟩ := hW
  have hopen : IsOpen {z | matrixElim M τ z I ≠ 0} :=
    isOpen_ne_fun (continuousGt_22 hτ I) continuous_const
  obtain ⟨z1Impl, hW1Impl, h01Impl⟩ :
      ∃ z1Impl, matrixElim M τ z1Impl I ≠ 0 ∧ expInProof_2 M τ z1Impl (I none) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have logHeightLeFinrank : (fun z => expInProof_2 M τ z (I none)) =ᶠ[nhds z0] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds hz0Impl] with z hz using hcon z hz
    apply hz0Impl
    unfold matrixElim
    apply Matrix.det_eq_zero_of_row_eq_zero none
    intro t
    cases t with
    | none => simpa using logHeightLeFinrank.eq_of_nhds
    | some k => simp [logHeightLeFinrank.fderiv_eq]
  set realInProof_3 : (Fin g → ℂ) → ℂ := fun z => expInProof_2 M τ z (I none) with hθ₀
  set R : (Fin g → ℂ) → Fin g → ℂ := fun z j =>
    expInProof_2 M τ z (I (some j)) / expInProof_2 M τ z (I none) with hR
  have hAnalyticAtIdentity_3 : AnalyticAt ℂ R z1Impl :=
    AnalyticAt.pi fun j => ((hA _) z1Impl (Set.mem_univ _)).div ((hA _) z1Impl (Set.mem_univ _)) h01Impl
  set D := fderiv ℂ R z1Impl with hD
  have hInsertNotMem : HasFDerivAt R D z1Impl := hAnalyticAtIdentity_3.differentiableAt.hasFDerivAt
  have hInjectiveEqBy_32 : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro v hvImpl
    by_contra hvne
    have mulLeAdd : ∀ j : Fin g, realInProof_3 z1Impl * fderiv ℂ (fun w => expInProof_2 M τ w (I (some j))) z1Impl v =
        expInProof_2 M τ z1Impl (I (some j)) * fderiv ℂ realInProof_3 z1Impl v := by
      intro j
      have hHasFDerivAtIdentity : HasFDerivAt (fun w => R w j) ((ContinuousLinearMap.proj j).comp D) z1Impl :=
        hasFDerivAt_pi'.1 hInsertNotMem j
      have h0d : HasFDerivAt realInProof_3 (fderiv ℂ realInProof_3 z1Impl) z1Impl :=
        ((hA _) z1Impl (Set.mem_univ _)).differentiableAt.hasFDerivAt
      have hprodImpl : HasFDerivAt (fun w => R w j * realInProof_3 w)
          (R z1Impl j • fderiv ℂ realInProof_3 z1Impl + realInProof_3 z1Impl • (ContinuousLinearMap.proj j).comp D) z1Impl :=
        hHasFDerivAtIdentity.mul h0d
      have heq : (fun w => R w j * realInProof_3 w) =ᶠ[nhds z1Impl]
          fun w => expInProof_2 M τ w (I (some j)) := by
        filter_upwards [(isOpen_ne_fun (hcont (I none)) continuous_const).mem_nhds h01Impl]
          with w hw
        simp only [hR, hθ₀]
        exact div_mul_cancel₀ _ hw
      rw [← heq.fderiv_eq, hprodImpl.fderiv]
      have hvj : (D v) j = 0 := by rw [hvImpl]; rfl
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hvj, smul_eq_mul,
        mul_zero, add_zero]
      simp only [hR, hθ₀]
      field_simp
    apply hW1Impl
    unfold matrixElim
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun t => t.elim (-(fderiv ℂ realInProof_3 z1Impl v)) fun k => realInProof_3 z1Impl * v k, ?_, ?_⟩
    · intro h0
      apply hvne
      funext k
      have := congr_fun h0 (some k)
      simpa [h01Impl, hθ₀] using this
    · funext s
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_option,
        Option.elim, Pi.zero_apply]
      have hsum : ∑ k : Fin g, fderiv ℂ (fun w => expInProof_2 M τ w (I s)) z1Impl (Pi.single k 1) *
          (realInProof_3 z1Impl * v k) = realInProof_3 z1Impl * fderiv ℂ (fun w => expInProof_2 M τ w (I s)) z1Impl v := by
        rw [singleIdentity_66 _ v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      cases s with
      | none => simp only [hθ₀]; ring
      | some j => rw [mulLeAdd j]; ring
  have hSurjectiveIdentity_5 : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := (D : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ))).mp hInjectiveEqBy_32
  let E := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hInjectiveEqBy_32)
    (LinearMap.range_eq_top.mpr hSurjectiveIdentity_5)
  have hstrict : HasStrictFDerivAt R (E : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) z1Impl := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hAnalyticAtIdentity_3.hasStrictFDerivAt
  have hV : {z | realInProof_3 z ≠ 0} ∈ nhds z1Impl :=
    (isOpen_ne_fun (hcont (I none)) continuous_const).mem_nhds h01Impl
  have himgImpl : R '' {z | realInProof_3 z ≠ 0} ∈ nhds (R z1Impl) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map hV
  obtain ⟨U, hUsubImpl, hUo, hHUsubMemNhdsIff⟩ := mem_nhds_iff.mp himgImpl
  refine pEqZero_52 p U hUo ⟨_, hHUsubMemNhdsIff⟩ fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := hUsubImpl hw
  exact hp z hz

private def mvPolynomialInProof_192 {L σ : Type} [Field L] (φ : ℂ →+ L) (p : MvPolynomial σ ℂ) :
    MvPolynomial σ L :=
  ∑ m ∈ p.support, monomial m (φ (p.coeff m))

private lemma mvPolynomialEqCoeff_6 {L σ : Type} [Field L] (φ : ℂ →+ L) (p : MvPolynomial σ ℂ)
    (n : σ →₀ ℕ) : (mvPolynomialInProof_192 φ p).coeff n = φ (p.coeff n) := by
  classical
  unfold mvPolynomialInProof_192
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]

private lemma mvPolynomialIdentity_642 {L σ : Type} [Field L] (φ : ℂ →+ L) (p q : MvPolynomial σ ℂ) :
    mvPolynomialInProof_192 φ (p + q) = mvPolynomialInProof_192 φ p + mvPolynomialInProof_192 φ q := by
  ext n
  simp [mvPolynomialEqCoeff_6]

private lemma mvPolynomialEqMonomial_16 {L σ : Type} [Field L] (φ : ℂ →+ L) (m : σ →₀ ℕ) (a : ℂ) :
    mvPolynomialInProof_192 φ (monomial m a) = monomial m (φ a) := by
  classical
  ext n
  rw [mvPolynomialEqCoeff_6, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

private lemma mvPolynomialIdentity_483 {L σ : Type} [Field L] (i : L →+* ℂ) (φ : ℂ →+ L)
    (hφ : ∀ a l, φ (a * i l) = φ a * l) (h : MvPolynomial σ ℂ) (q : MvPolynomial σ L) :
    mvPolynomialInProof_192 φ (h * MvPolynomial.map i q) = mvPolynomialInProof_192 φ h * q := by
  classical
  ext n
  rw [mvPolynomialEqCoeff_6, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MvPolynomial.coeff_map, hφ, mvPolynomialEqCoeff_6]

private lemma mvPolynomialEqRename_2 {L σ ι : Type} [Field L] (φ : ℂ →+ L) (f : σ → ι)
    (p : MvPolynomial σ ℂ) : mvPolynomialInProof_192 φ (rename f p) = rename f (mvPolynomialInProof_192 φ p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a => rw [rename_monomial, mvPolynomialEqMonomial_16, mvPolynomialEqMonomial_16, rename_monomial]
  | add p q hp hq => rw [map_add, mvPolynomialIdentity_642, mvPolynomialIdentity_642, hp, hq, map_add]

private lemma renameDistinct {L : Type} [Field L] (i : L →+* ℂ) {σ ι : Type}
    (f : σ → ι) (J : Ideal (MvPolynomial ι L)) (G : MvPolynomial σ ℂ) (hG : G ≠ 0)
    (hmem : rename f G ∈ Ideal.map (MvPolynomial.map i) J) :
    ∃ G' : MvPolynomial σ L, G' ≠ 0 ∧ rename f G' ∈ J := by
  classical
  let _ : Algebra L ℂ := i.toAlgebra
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hG
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual L ℂ, ψ (G.coeff m) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hm ((Module.forall_dual_apply_eq_zero_iff L (G.coeff m)).mp hcon)
  set φ : ℂ →+ L := ψ.toAddMonoidHom with hDerivativeIdentity_4
  have hφ : ∀ a l, φ (a * i l) = φ a * l := by
    intro a l
    have halImpl : a * i l = l • a := by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
    simp only [hDerivativeIdentity_4, LinearMap.toAddMonoidHom_coe, halImpl, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ x ∈ Ideal.map (MvPolynomial.map i) J, ∀ h, mvPolynomialInProof_192 φ (h * x) ∈ J := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      intro h
      rw [mvPolynomialIdentity_483 i φ hφ]
      exact J.mul_mem_left _ hq
    | zero =>
      intro h
      have : mvPolynomialInProof_192 φ (h * 0) = 0 := by
        ext n
        simp [mvPolynomialEqCoeff_6]
      rw [this]
      exact J.zero_mem
    | add x y _ _ hx hy =>
      intro h
      rw [mul_add, mvPolynomialIdentity_642]
      exact J.add_mem (hx h) (hy h)
    | smul a x _ hx =>
      intro h
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (h * a)
  refine ⟨mvPolynomialInProof_192 φ G, fun h0 => hψ ?_, ?_⟩
  · have := congrArg (fun p => p.coeff m) h0
    simpa [mvPolynomialEqCoeff_6, hDerivativeIdentity_4] using this
  · rw [← mvPolynomialEqRename_2]
    simpa using key _ hmem 1

private lemma homogeneousComponentEqRename_3 {R : Type} [CommSemiring R] {σ ι : Type} (f : σ → ι)
    (P : MvPolynomial σ R) (d : ℕ) :
    homogeneousComponent d (rename f P) = rename f (homogeneousComponent d P) :=
  (rename_homogeneousComponent d P).symm

private lemma aevalEqAlgebraMap_3 {L K σ : Type} [Field L] [Field K] [Algebra L K]
    {H : MvPolynomial σ L} {d : ℕ} (hH : H.IsHomogeneous d) (t : K) (u : σ → K) :
    aeval (fun o => t * u o) H = t ^ d * aeval u H := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdegImpl : ∑ i ∈ m.support, m i = d := by
    have := hH (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at this
    simpa [Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private lemma aevalIdentity_361 {L K ι : Type} [Field L] [Field K] [Algebra L K]
    {H : MvPolynomial (Option ι) L} {d : ℕ} (hH : H.IsHomogeneous d) (u : Option ι → K)
    (hu : u none ≠ 0) :
    aeval (fun j => u (some j) / u none)
        (aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H) =
      (u none)⁻¹ ^ d * aeval u H := by
  have hcomp : aeval (fun j => u (some j) / u none)
      (aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H) =
      aeval (fun o => (u none)⁻¹ * u o) H := by
    change aeval _ (bind₁ _ H) = _
    rw [aeval_bind₁]
    congr 2
    funext o
    cases o <;> simp [div_eq_inv_mul, hu]
  rw [hcomp, aevalEqAlgebraMap_3 hH]

private lemma pNeAeval_4 {L : Type} [Field L] [Infinite L] {ι K : Type} [Field K]
    [Algebra L K] (H : MvPolynomial (Option ι) L) (d : ℕ) (hH : H.IsHomogeneous d)
    (hNeInProof : H ≠ 0) (u : Option ι → K) (hu : u none ≠ 0) (h : aeval u H = 0) :
    ∃ p : MvPolynomial ι L, p ≠ 0 ∧ aeval (fun j => u (some j) / u none) p = 0 := by
  refine ⟨aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H, fun hp => hNeInProof ?_,
    by rw [aevalIdentity_361 hH u hu, h, mul_zero]⟩
  have hX : (X none : MvPolynomial (Option ι) L) * H = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [map_zero, map_mul, eval_X]
    by_cases hvImpl : v none = 0
    · rw [hvImpl, zero_mul]
    · have h1 := aevalIdentity_361 (K := L) hH v hvImpl
      rw [hp, map_zero] at h1
      have h2 : aeval v H = 0 := by
        have := h1.symm
        rwa [mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hvImpl))] at this
      have h3 : eval v H = 0 := h2
      rw [h3, mul_zero]
  exact (mul_eq_zero.mp hX).resolve_left (X_ne_zero _)

private def arithmeticAbelianHeights_314 (c : CharZeroDerivationRankGermData g M) : CharZeroDerivationRankGermData g (2 * M) :=
  (fun j => ⟨2 * (c.1 j : ℕ), by have := (c.1 j).2; omega⟩,
    fun j => ⟨2 * (c.2 j : ℕ), by have := (c.2 j).2; omega⟩)

private lemma mulIdentity_1410 (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : CharZeroDerivationRankGermData g M) :
    expInProof_2 (2 * M) τ z (arithmeticAbelianHeights_314 c) = expInProof_2 M τ z c := by
  unfold expInProof_2 arithmeticAbelianHeights_314
  refine tsum_congr fun n => ?_
  simp only [Nat.cast_mul, Nat.cast_ofNat,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)]

private lemma valueNeZero_354 {L : Type} [Field L] {i : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} (hcone : RingHomKerCondition L i τ M F ρ)
    (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (hW : ∃ z, matrixElim M τ z I ≠ 0) :
    ρ (X (I none)) ≠ 0 := by
  obtain ⟨z, hz⟩ := hW
  intro h0
  have hrel : X (I none) ∈ idealMvPolynomial_3 L i τ M := by
    rw [← hcone]; exact RingHom.mem_ker.mpr h0
  rw [evalIff_64] at hrel
  have hθ : (fun w => expInProof_2 M τ w (I none)) = fun _ => 0 :=
    funext fun w => by simpa using hrel w
  apply hz
  apply Matrix.det_eq_zero_of_row_eq_zero none
  intro t
  cases t with
  | none => simpa using hrel z
  | some k => simp [hθ]

theorem hconeInfinite (h : MatrixSiegelCondition_24) : MatrixSiegelCondition_128 := by
  intro g M hM τ hτ L _ _ i F _ _ ρ hcone hClosedBallMembership hgen I hW
  have : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have hc0 : ρ (X (I none)) ≠ 0 := valueNeZero_354 hcone I hW
  have hρ : ∀ P, ρ P = aeval (fun c => ρ (X c)) P := fun P => by
    conv_lhs => rw [MvPolynomial.aeval_unique ρ]
    rfl
  have hmem : ∀ c, ρ (X c) / ρ (X (I none)) ∈ intermediateFieldInProof_4 hM ρ := by
    intro c
    have e : ρ (X c) / ρ (X (I none)) = (ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM))) /
        (ρ (X (I none)) / ρ (X (arithmeticAbelianHeights_5 hM))) := by
      field_simp
    rw [e]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨I none, rfl⟩)
  let s : CharZeroDerivationRankGermData g M → intermediateFieldInProof_4 hM ρ := fun c => ⟨_, hmem c⟩
  let x : Fin g → intermediateFieldInProof_4 hM ρ := fun j => s (I (some j))
  refine ⟨x, fun j => rfl, ?_⟩
  have hAlgebraicIndependentIdentity_2 : AlgebraicIndependent L
      (fun j : Fin g => ρ (X (I (some j))) / ρ (X (I none))) := by
    rw [algebraicIndependent_iff]
    intro p hp
    obtain ⟨H, D, hH⟩ := evalDistinct_8 p
    have hrel : rename I H ∈ idealMvPolynomial_3 L i τ M := by
      rw [← hcone, RingHom.mem_ker, hρ, aeval_rename, aeval_def]
      rw [hH F (algebraMap L F) ((fun c => ρ (X c)) ∘ I) hc0]
      rw [aeval_def] at hp
      simp only [Function.comp_apply]
      rw [hp, mul_zero]
    rw [evalIff_64] at hrel
    have hpi : p.map i = 0 := by
      refine pEqZero_26 hτ I hW _ fun z hz => ?_
      have h1 := hrel z
      rw [eval₂_rename, hH ℂ i _ hz] at h1
      rw [eval_map]
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hz)
    exact (MvPolynomial.map_injective i i.injective) (by rw [hpi, map_zero])
  have hind : AlgebraicIndependent L x :=
    AlgebraicIndependent.of_comp (intermediateFieldInProof_4 hM ρ).val hAlgebraicIndependentIdentity_2
  have halg : ∀ c, IsAlgebraic (IntermediateField.adjoin L (Set.range x)) (s c) := by
    intro c
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_cases hcc : c = I none
    · subst hcc
      have : s (I none) = 1 := Subtype.ext (div_self hc0)
      rw [this]; exact isAlgebraic_one
    by_contra hc
    have hopt : AlgebraicIndependent L (fun o : Option (Fin g) => o.elim (s c) x) :=
      AlgebraicIndependent.option_iff.mpr ⟨hind, hc⟩
    have hF := hopt.map' (f := (intermediateFieldInProof_4 hM ρ).val) Subtype.val_injective
    let cs : Option (Option (Fin g)) → CharZeroDerivationRankGermData g M :=
      fun o => o.elim (I none) fun o' => o'.elim c fun j => I (some j)
    have hg : 1 ≤ g := by
      rcases Nat.eq_zero_or_pos g with rfl | hg
      · exact absurd (Subsingleton.elim _ _) hcc
      · exact hg
    set J := idealMvPolynomial_7 ℂ (RingHom.id ℂ) τ (2 * M) (Equiv.refl _) (fun _ => 1)
      with hJdef
    have hJImpl : J = idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ (2 * M) := by
      simp only [hJdef, idealMvPolynomial_7, idealMvPolynomial_3, Equiv.refl_apply, one_mul]
    let e : Fin (g + 2) ≃ Option (Option (Fin g)) :=
      (_root_.finSuccEquiv (g + 1)).trans (Equiv.optionCongr (_root_.finSuccEquiv g))
    let f2 : Option (Option (Fin g)) → CharZeroDerivationRankGermData g (2 * M) :=
      fun o => arithmeticAbelianHeights_314 (cs o)
    let v : Option (Option (Fin g)) → MvPolynomial (CharZeroDerivationRankGermData g (2 * M)) ℂ ⧸ J :=
      fun o => Ideal.Quotient.mk J (X (f2 o))
    have hDepPos_3 := (h g (2 * M) τ (Equiv.refl _) (fun _ => 1) hg (by omega) (dvd_mul_right 2 M)
      hτ fun _ => one_ne_zero).2 (v ∘ e)
    rw [algebraicIndependent_equiv, algebraicIndependent_iff] at hDepPos_3
    push Not at hDepPos_3
    obtain ⟨G, hEqInProof_36, hG⟩ := hDepPos_3
    have hvImpl : aeval v G = Ideal.Quotient.mkₐ ℂ J (rename f2 G) := by
      rw [MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ ℂ J), aeval_rename]
      rfl
    have hRenameEqBy_3 : rename f2 G ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, ← hvImpl, hEqInProof_36]
    rw [hJImpl, evalIff_64] at hRenameEqBy_3
    have hGLeJ : rename cs G ∈ idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M := by
      rw [evalIff_64]
      intro z
      have := hRenameEqBy_3 z
      rw [eval₂_rename] at this ⊢
      simpa only [f2, Function.comp_def, mulIdentity_1410] using this
    obtain ⟨G', hG', hHGRenameDistinct⟩ := renameDistinct i cs _ G hG (hgen hGLeJ)
    obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d G' ≠ 0 := by
      by_contra hallImpl
      push Not at hallImpl
      apply hG'
      rw [← sum_homogeneousComponent G']
      exact Finset.sum_eq_zero fun d _ => hallImpl d
    have hHcone_3 := eqZeroOrPosIsEmpty g M hg L i τ hτ _ hHGRenameDistinct d
    rw [homogeneousComponentEqRename_3, ← hcone, RingHom.mem_ker, hρ, aeval_rename] at hHcone_3
    obtain ⟨p, hp, hp0⟩ := pNeAeval_4 _ d (homogeneousComponent_isHomogeneous d G')
      hd ((fun c => ρ (X c)) ∘ cs) hc0 hHcone_3
    rw [algebraicIndependent_iff] at hF
    apply hp
    apply hF
    have hfunImpl : (⇑(intermediateFieldInProof_4 hM ρ).val ∘ fun o : Option (Fin g) => o.elim (s c) x) =
        fun j => ((fun c => ρ (X c)) ∘ cs) (some j) / ((fun c => ρ (X c)) ∘ cs) none := by
      funext o
      cases o <;> rfl
    rw [hfunImpl]
    exact hp0
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨hind, ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set E := IntermediateField.adjoin L (Set.range x)
  have hallImpl : ∀ k : intermediateFieldInProof_4 hM ρ, k ∈ algebraicClosure E (intermediateFieldInProof_4 hM ρ) := by
    intro k
    have hgen' : ∀ c, (⟨ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM)),
        IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : intermediateFieldInProof_4 hM ρ) ∈
          algebraicClosure E (intermediateFieldInProof_4 hM ρ) := by
      intro c
      have e : (⟨ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM)),
          IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : intermediateFieldInProof_4 hM ρ) =
            s c / s (arithmeticAbelianHeights_5 hM) := by
        apply Subtype.ext
        simp only [s, IntermediateField.coe_div]
        field_simp
      rw [e]
      exact div_mem (mem_algebraicClosure_iff.mpr (halg c))
        (mem_algebraicClosure_iff.mpr (halg _))
    let T := ((algebraicClosure E (intermediateFieldInProof_4 hM ρ)).restrictScalars L).map
      (intermediateFieldInProof_4 hM ρ).val
    have hle : intermediateFieldInProof_4 hM ρ ≤ T := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨c, rfl⟩
      exact ⟨_, hgen' c, rfl⟩
    obtain ⟨y, hy, hyk⟩ := hle k.2
    have : y = k := Subtype.ext hyk
    exact this ▸ hy
  exact ⟨fun k => mem_algebraicClosure_iff.mp (hallImpl k)⟩

end Arithmetic.AbelianHeights
