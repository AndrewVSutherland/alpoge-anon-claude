module
public import P.FaltingsHeightBounds.SiegelReductionConstants.MaxCondition

public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition3

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

private theorem cardIdentity_20 (g : ℕ) : Fintype.card (arithmeticAbelianHeights g) = g * (g + 1) / 2 := by
  have mulLeAdd : ∀ b : Fin g, (∑ a : Fin g, if a ≤ b then 1 else 0) = (b : ℕ) + 1 := fun b => by
    rw [← Finset.card_filter, ← Fin.card_Iic b]
    congr 1
    ext a
    simp
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hcard : Fintype.card (arithmeticAbelianHeights g) = ∑ i ∈ Finset.range g, (i + 1) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
    simp_rw [mulLeAdd]
    exact Fin.sum_univ_eq_sum_range (fun i => i + 1) g
  have := hsum g
  omega

private theorem aevalEqEval_12 {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    aeval x p = eval x p := rfl

private theorem evalIdentity_103 {ι σ : Type} (y : ι → ℂ) (q : σ → MvPolynomial ι ℂ)
    (R : MvPolynomial σ ℂ) : eval y (aeval q R) = eval (fun j => eval y (q j)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

private theorem matrixSiegelSubsetZeroLocus (g M : ℕ) :
    matrixSiegel_2 g M ⊆ zeroLocus ℂ (idealMvPolynomial_17 g M) :=
  fun _ hx _ hp => hp _ hx

private theorem evalEqZero_51 {g M : ℕ} {T : Finset (CharZeroDerivationRankGermData g M)}
    (hT : BijOnCondition M T) : eval 0 (mvPolynomialInProof_24 T) = 0 := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn (show ((0 : Fin g → ℕ), (0 : Fin g → ℕ)) ∈
    {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun j => by simp)
  simp only [mvPolynomialInProof_24, map_prod, eval_X]
  exact Finset.prod_eq_zero hc rfl

private theorem dLeAdd {g M d : ℕ} (htrImpl : MvPolynomialAevalCondition_12)
    {h : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ} {𝒢 : CoordMvPolynomialSepEqnData (CharZeroDerivationRankGermData g M) d}
    (h𝒢 : 𝒢.EqnMonicCondition (idealMvPolynomial_17 g M) h) : d ≤ g * (g + 1) / 2 + 1 := by
  by_contra hd
  have hd' : g * (g + 1) / 2 + 2 ≤ d := by omega
  obtain ⟨R, hR, hmem⟩ := htrImpl g M fun j => 𝒢.coord (Fin.castLE hd' j)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hd') R) ?_ ?_
  · exact (rename_injective _ (Fin.castLE_injective hd')).ne_iff.2 hR
  · rw [aeval_rename]
    exact hmem

private theorem continuousInProof_4 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => mvPolynomialInProof_21 F p.1 p.2 := by
  simp only [mvPolynomialInProof_21, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem isPreconnectedDistinct {ι : Type} [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : CoordMvPolynomialSepEqnData ι d} (hmcImpl : PolynomialMvPolynomialCondition_6)
    (h𝒢 : 𝒢.EqnMonicCondition P h) :
    IsPreconnected (zeroLocus ℂ P ∩ {x | eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0}) := by
  obtain ⟨hmonImpl, hirr, hD, -, -, oneLeExpExp, hnum, hlift, hsep⟩ := h𝒢
  have hC := (hmcImpl d 𝒢.eqn 𝒢.metricStrictBound hmonImpl hirr hD hsep).isPreconnected
  let ψ : (Fin d → ℂ) × ℂ → ι → ℂ := fun p i => mvPolynomialInProof_21 (𝒢.polynomialMvPolynomial_4 i) p.1 p.2 / eval p.1 𝒢.metricStrictBound
  have hψ : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 →
      ψ (𝒢.imLmEqReLm x, eval x 𝒢.sep) = x := fun x hx hs => funext fun i => by
    change mvPolynomialInProof_21 (𝒢.polynomialMvPolynomial_4 i) (𝒢.imLmEqReLm x) (eval x 𝒢.sep) / eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound = x i
    rw [div_eq_iff hs, mul_comm]
    exact ((hnum x hx hs).2 i).symm
  have himage : ψ '' {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.metricStrictBound ≠ 0 ∧ mvPolynomialInProof_21 𝒢.eqn p.1 p.2 = 0} =
      zeroLocus ℂ P ∩ {x | eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0} := by
    ext x
    constructor
    · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
      obtain ⟨x, hx, rfl, rfl⟩ := hlift s y hs hy
      rw [hψ x hx hs]
      exact ⟨hx, hs⟩
    · rintro ⟨hx, hs⟩
      exact ⟨(𝒢.imLmEqReLm x, eval x 𝒢.sep), ⟨hs, oneLeExpExp x hx⟩, hψ x hx hs⟩
  rw [← himage]
  refine hC.image ψ (continuousOn_pi.2 fun i => ?_)
  exact (continuousInProof_4 _).continuousOn.div
    ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1

private theorem wSubsetK {X : Type*} [TopologicalSpace X] {W K : Set X}
    (hW : IsPreconnected W) (hopen : ∀ x ∈ W ∩ K, ∃ O ∈ nhds x, W ∩ O ⊆ K)
    (hclosed : W ∩ closure K ⊆ K) (hNeInProof : (W ∩ K).Nonempty) : W ⊆ K := by
  have := isPreconnected_iff_preconnectedSpace.1 hW
  let S : Set W := {y | (y : X) ∈ K}
  have hS : IsClopen S := by
    constructor
    · have hSc : S = Subtype.val ⁻¹' closure K := by
        ext y
        exact ⟨fun hy => subset_closure hy, fun hy => hclosed ⟨y.2, hy⟩⟩
      rw [hSc]
      exact isClosed_closure.preimage continuous_subtype_val
    · rw [isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨O, hO, hOSubsetK⟩ := hopen y ⟨y.2, hy⟩
      exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
        fun z hz => hOSubsetK ⟨z.2, hz⟩
  obtain ⟨x, hxW, hxK⟩ := hNeInProof
  have huniv := (isClopen_iff.1 hS).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨⟨x, hxW⟩, hxK⟩)
  intro y hy
  have hyS : (⟨y, hy⟩ : W) ∈ S := huniv ▸ Set.mem_univ _
  exact hyS

private theorem zeroLocusSubsetMatrixSiegel_2 {g M d : ℕ} (hsmImpl : MatrixSiegelCondition_5)
    (zeroLocusInProof : IdealMvPolynomialCondition_15) {h : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ}
    {𝒢 : CoordMvPolynomialSepEqnData (CharZeroDerivationRankGermData g M) d} (h𝒢 : 𝒢.EqnMonicCondition (idealMvPolynomial_17 g M) h)
    (hd : d ≤ g * (g + 1) / 2 + 1) (h0 : eval 0 h = 0)
    (hjacImpl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∃ f : Frame g M, genFinsuppMembership M τ f ≠ 0)
    {x : CharZeroDerivationRankGermData g M → ℂ} (hxK : x ∈ matrixSiegel_2 g M)
    (hxD : eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0) :
    ∃ O ∈ nhds x, zeroLocus ℂ (idealMvPolynomial_17 g M) ∩ O ⊆ matrixSiegel_2 g M := by
  obtain ⟨τ, hτ, s, rfl⟩ := hxK
  have hxZImpl := matrixSiegelSubsetZeroLocus g M ⟨τ, hτ, s, rfl⟩
  have hs : s ≠ 0 := by
    rintro rfl
    exact (h𝒢.2.2.2.2.2.2.1 _ hxZImpl hxD).1 (by rw [zero_smul]; exact h0)
  obtain ⟨ε, hε, hchart, hsmooth⟩ := hsmImpl g M τ hτ
  obtain ⟨f, hf⟩ := hjacImpl τ hτ
  let θ : CharZeroDerivationRankGermData g M → (arithmeticAbelianHeights g → ℂ) → ℂ :=
    fun c t => expInProof M (matrixInProof_77 τ t) c
  let Φ : ℂ × (arithmeticAbelianHeights g → ℂ) → CharZeroDerivationRankGermData g M → ℂ := fun w c => w.1 * θ c w.2
  have hMatrixIdentity_41 : matrixInProof_77 τ 0 = τ := by simp [matrixInProof_77]
  have hΦ : ∀ w, Φ w = w.1 • expInProof_4 M (matrixInProof_77 τ w.2) := fun w => rfl
  have mvPowerSeriesConstantCoeff_4 : Φ (s, 0) = s • expInProof_4 M τ := by rw [hΦ, hMatrixIdentity_41]
  have hdiff : ∀ c, HasFDerivAt (θ c) (fderiv ℂ (θ c) 0) 0 := fun c =>
    (((hsmooth c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero).hasFDerivAt
  have hMulNePiNeZero : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hLogBound_36 : ∀ c p, fderiv ℂ (θ c) 0 (Pi.single p 1) =
      2 * Real.pi * I * derivExp M τ c p := fun c p => by
    have hl : HasDerivAt (fun z : ℂ => z • (Pi.single p 1 : arithmeticAbelianHeights g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p (1 : ℂ) : arithmeticAbelianHeights g → ℂ)
    have hc := (hdiff c).comp_hasDerivAt_of_eq 0 hl (by simp)
    have heq : (θ c ∘ fun z : ℂ => z • (Pi.single p 1 : arithmeticAbelianHeights g → ℂ)) =
        fun z => expInProof M (τ + z • matrixInProof_67 p) c := by
      funext z
      simp only [Function.comp, θ, matrixInProof_77]
      congr 2
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
      simp
    rw [heq] at hc
    rw [derivExp, hc.deriv]
    field_simp
  have hD : ∀ c (v : arithmeticAbelianHeights g → ℂ), fderiv ℂ (θ c) 0 v =
      ∑ p, v p * (2 * Real.pi * I * derivExp M τ c p) := fun c v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show (Pi.single p (v p) : arithmeticAbelianHeights g → ℂ) = v p • Pi.single p 1 by
      ext q; by_cases hq : q = p <;> simp [hq], map_smul, smul_eq_mul, hLogBound_36]
  have hNatDegreeLeG : HasFDerivAt Φ (ContinuousLinearMap.pi fun c =>
      s • (fderiv ℂ (θ c) 0).comp (ContinuousLinearMap.snd ℂ ℂ (arithmeticAbelianHeights g → ℂ)) +
        θ c 0 • ContinuousLinearMap.fst ℂ ℂ (arithmeticAbelianHeights g → ℂ)) (s, 0) :=
    hasFDerivAt_pi.2 fun c => by
      have h1 : HasFDerivAt (fun w : ℂ × (arithmeticAbelianHeights g → ℂ) => w.1)
          (ContinuousLinearMap.fst ℂ ℂ (arithmeticAbelianHeights g → ℂ)) (s, 0) := hasFDerivAt_fst
      have h2 := (hdiff c).comp ((s, 0) : ℂ × (arithmeticAbelianHeights g → ℂ))
        (hasFDerivAt_snd (𝕜 := ℂ) (p := ((s, 0) : ℂ × (arithmeticAbelianHeights g → ℂ))))
      exact h1.mul h2
  have hinj : Function.Injective (fderiv ℂ Φ (s, 0)) := by
    rw [hNatDegreeLeG.fderiv, injective_iff_map_eq_zero]
    rintro ⟨μ, v⟩ hvImpl
    have mulLeAdd : ∀ c, s * fderiv ℂ (θ c) 0 v + expInProof M τ c * μ = 0 := fun c => by
      have := congrFun hvImpl c
      simpa [θ, hMatrixIdentity_41] using this
    let u : Option (arithmeticAbelianHeights g) → ℂ := fun t => t.elim μ fun p => s * (2 * Real.pi * I) * v p
    have hu : (Matrix.of fun a t : Option (arithmeticAbelianHeights g) =>
        t.elim (expInProof M τ (f a)) fun p => derivExp M τ (f a) p) *ᵥ u = 0 := by
      funext a
      rw [Pi.zero_apply, ← mulLeAdd (f a), hD, mulVec, dotProduct, Fintype.sum_option, Finset.mul_sum,
        add_comm]
      simp only [of_apply, Option.elim, u]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have hu0 := Matrix.eq_zero_of_mulVec_eq_zero hf hu
    have hμ : μ = 0 := congrFun hu0 none
    have hv0Impl : v = 0 := funext fun p => by
      have := congrFun hu0 (some p)
      simpa [u, hs, Real.pi_ne_zero, I_ne_zero] using this
    rw [hμ, hv0Impl]
    rfl
  have hcont : ContDiffOn ℂ 1 Φ (Set.univ ×ˢ Metric.ball 0 ε) :=
    contDiffOn_pi.2 fun c => contDiffOn_fst.mul ((hsmooth c).comp contDiffOn_snd fun w hw => hw.2)
  have hmaps : ∀ w ∈ Set.univ ×ˢ Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε,
      Φ w ∈ zeroLocus ℂ (idealMvPolynomial_17 g M) := fun w hw =>
    matrixSiegelSubsetZeroLocus g M
      ⟨matrixInProof_77 τ w.2, hchart _ (mem_ball_zero_iff.1 hw.2), w.1, hΦ w⟩
  have hdim : d ≤ Module.finrank ℂ (ℂ × (arithmeticAbelianHeights g → ℂ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      cardIdentity_20]
    omega
  obtain ⟨O, hO, hOsub⟩ := zeroLocusInProof _ _ h d 𝒢 h𝒢 (ℂ × (arithmeticAbelianHeights g → ℂ)) hdim Φ
    (Set.univ ×ˢ Metric.ball 0 ε) (s, 0) (isOpen_univ.prod Metric.isOpen_ball)
    ⟨trivial, Metric.mem_ball_self hε⟩ hcont hinj hmaps (by rw [mvPowerSeriesConstantCoeff_4]; exact hxD)
  refine ⟨O, mvPowerSeriesConstantCoeff_4 ▸ hO, fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hOsub hy
  exact ⟨matrixInProof_77 τ w.2, hchart _ (mem_ball_zero_iff.1 hw.2), w.1, hΦ w⟩

theorem hprimeHclosed : ThetaEmbeddingBounds.ArithmeticAbelianHeightsCondition_166 := by
  intro L₁ L₂ hprime htrImpl hjacImpl hsmImpl hclosed hBallContinuousOn hdenseImpl hmcImpl zeroLocusInProof g
  obtain ⟨hM₁, hZeroLocus_2⟩ := hjacImpl g
  obtain ⟨hM₂, hSubfieldIdentity_5⟩ := hclosed g
  beta_reduce
  generalize L₁ g = M₁ at hM₁ hZeroLocus_2 ⊢
  generalize L₂ g = M₂ at hM₂ hSubfieldIdentity_5 ⊢
  refine ⟨Nat.mul_pos hM₁ hM₂, fun M hM hdvd x hx hχ => ?_⟩
  have hDvdTransIdentity : M₁ ∣ M := dvd_trans (dvd_mul_right _ _) hdvd
  have hDvdTransIdentity_2 : M₂ ∣ M := dvd_trans (dvd_mul_left _ _) hdvd
  obtain ⟨T, hT, hEvalGtInl⟩ := hχ
  have hP := hprime g M
  have hRenameIdentity_2 : mvPolynomialInProof_24 T ∉ idealMvPolynomial_17 g M := fun hmem => hEvalGtInl (hx _ hmem)
  obtain ⟨d, 𝒢, h𝒢⟩ := hBallContinuousOn _ (idealMvPolynomial_17 g M) hP (mvPolynomialInProof_24 T) hRenameIdentity_2
  have hAlgebraMapNeNeEq : zeroLocus ℂ (idealMvPolynomial_17 g M) ∩ {y | eval (𝒢.imLmEqReLm y) 𝒢.metricStrictBound ≠ 0} ⊆
      matrixSiegel_2 g M := by
    refine wSubsetK (isPreconnectedDistinct hmcImpl h𝒢) ?_ ?_ ?_
    · rintro y ⟨⟨-, hyDImpl⟩, hIsIntegralIdentity⟩
      obtain ⟨O, hO, hOSubsetK⟩ := zeroLocusSubsetMatrixSiegel_2 hsmImpl zeroLocusInProof h𝒢 (dLeAdd htrImpl h𝒢)
        (evalEqZero_51 hT) (hZeroLocus_2 M hM hDvdTransIdentity) hIsIntegralIdentity hyDImpl
      exact ⟨O, hO, fun z hz => hOSubsetK ⟨hz.1.1, hz.2⟩⟩
    · rintro y ⟨⟨hyZ, hyDImpl⟩, hSubfieldIdentity_2⟩
      exact hSubfieldIdentity_5 M hM hDvdTransIdentity_2 y hSubfieldIdentity_2 ⟨T, hT, (h𝒢.2.2.2.2.2.2.1 y hyZ hyDImpl).1⟩
    · have hNeInProof : aeval 𝒢.coord 𝒢.metricStrictBound ∉ idealMvPolynomial_17 g M := h𝒢.2.2.2.1 _ h𝒢.2.2.1
      simp only [idealMvPolynomial_17, mem_vanishingIdeal_iff, not_forall] at hNeInProof
      obtain ⟨y, hIsIntegralIdentity, hy⟩ := hNeInProof
      refine ⟨y, ⟨matrixSiegelSubsetZeroLocus g M hIsIntegralIdentity, ?_⟩, hIsIntegralIdentity⟩
      intro h0
      apply hy
      rw [aevalEqEval_12, evalIdentity_103]
      exact h0
  exact hSubfieldIdentity_5 M hM hDvdTransIdentity_2 x (closure_mono hAlgebraMapNeNeEq (hdenseImpl _ _ _ d 𝒢 hP h𝒢 hx)) ⟨T, hT, hEvalGtInl⟩

end Arithmetic.AbelianHeights
