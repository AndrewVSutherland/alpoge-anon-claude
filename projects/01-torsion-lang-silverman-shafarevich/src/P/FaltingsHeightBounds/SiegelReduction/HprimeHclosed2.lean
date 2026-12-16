module

public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition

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

private theorem zeroLocusInclusion (g M : ℕ) :
    matrixSiegel g M ⊆ zeroLocus ℂ (idealMvPolynomial_10 g M) :=
  fun _ hx _ hp => hp _ hx

private theorem evalEqZero_51 {g M : ℕ} {T : Finset (CharZeroDerivationRankGermData g M)}
    (hT : BijOnCondition M T) : eval 0 (mvPolynomialInProof_24 T) = 0 := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn (show ((0 : Fin g → ℕ), (0 : Fin g → ℕ)) ∈
    {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun j => by simp)
  simp only [mvPolynomialInProof_24, map_prod, eval_X]
  exact Finset.prod_eq_zero hc rfl

private theorem dLeAdd {g M d : ℕ} (htrImpl : MvPolynomialAevalCondition_15)
    {h : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ}
    {𝒢 : CoordMvPolynomialSepEqnData (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) d}
    (h𝒢 : 𝒢.EqnMonicCondition (idealMvPolynomial_10 g M) h) : d ≤ g * (g + 1) / 2 + g + 2 := by
  by_contra hd
  have hd' : g * (g + 1) / 2 + g + 3 ≤ d := by omega
  obtain ⟨R, hR, hmem⟩ := htrImpl g M fun j => 𝒢.coord (Fin.castLE hd' j)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hd') R) ?_ ?_
  · exact (rename_injective _ (Fin.castLE_injective hd')).ne_iff.2 hR
  · rw [aeval_rename]
    exact hmem

private theorem sumIdentity_367 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (c : CharZeroDerivationRankGermData g M) {L : (arithmeticAbelianHeights g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => expInProof M (matrixInProof_77 τ t) c) L 0)
    (v : arithmeticAbelianHeights g → ℂ) :
    L v = ∑ p, v p * (2 * Real.pi * I * derivExp M τ c p) := by
  have hMulNePiNeZero : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hLogBound_36 : ∀ p, L (Pi.single p 1) = 2 * Real.pi * I * derivExp M τ c p := by
    intro p
    have hl : HasDerivAt (fun z : ℂ => z • (Pi.single p 1 : arithmeticAbelianHeights g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p (1 : ℂ) : arithmeticAbelianHeights g → ℂ)
    have hc := hL.comp_hasDerivAt_of_eq 0 hl (by simp)
    have heq : ((fun t => expInProof M (matrixInProof_77 τ t) c) ∘
        fun z : ℂ => z • (Pi.single p 1 : arithmeticAbelianHeights g → ℂ)) =
        fun z => expInProof M (τ + z • matrixInProof_67 p) c := by
      funext z
      simp only [Function.comp, matrixInProof_77]
      congr 2
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
      simp
    rw [heq] at hc
    rw [derivExp, hc.deriv]
    field_simp
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (Pi.single p (v p) : arithmeticAbelianHeights g → ℂ) = v p • Pi.single p 1 by
    ext q; by_cases hq : q = p <;> simp [hq], map_smul, smul_eq_mul, hLogBound_36]

private theorem singleIdentity_104 {g : ℕ} (L : (Fin g → ℂ) →L[ℂ] ℂ) (u : Fin g → ℂ) :
    L u = ∑ j, u j * L (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (u j) : Fin g → ℂ) = u j • Pi.single j 1 by
    ext q; by_cases hq : q = j <;> simp [hq], map_smul, smul_eq_mul]

private theorem zeroLocusSubsetMatrixSiegel {g M d : ℕ} (hsmImpl : MatrixSiegelCondition_5)
    (hsmF : MatrixSiegelCondition_6) (zeroLocusInProof : IdealMvPolynomialCondition_15)
    {h : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ}
    {𝒢 : CoordMvPolynomialSepEqnData (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) d}
    (h𝒢 : 𝒢.EqnMonicCondition (idealMvPolynomial_10 g M) h) (hd : d ≤ g * (g + 1) / 2 + g + 2)
    (hOneBound_24 : ∀ y : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ, eval y h ≠ 0 →
      (fun c => y (Sum.inl c)) ≠ 0)
    (hOneBound_31 : ∀ y : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ, eval y h ≠ 0 →
      (fun c => y (Sum.inr c)) ≠ 0)
    (hjacImpl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∃ f : Frame g M, genFinsuppMembership M τ f ≠ 0)
    (matrixInProof_973 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ z : Fin g → ℂ,
      ∃ I : Option (Fin g) → CharZeroDerivationRankGermData g M, matrixElim M τ z I ≠ 0)
    {x : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ} (hxK : x ∈ matrixSiegel g M)
    (hxD : eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0) :
    ∃ O ∈ nhds x, zeroLocus ℂ (idealMvPolynomial_10 g M) ∩ O ⊆ matrixSiegel g M := by
  obtain ⟨τ, hτ, z₁, s, r, rfl⟩ := hxK
  have hxZImpl := zeroLocusInclusion g M ⟨τ, hτ, z₁, s, r, rfl⟩
  have hxh := (h𝒢.2.2.2.2.2.2.1 _ hxZImpl hxD).1
  have hs : s ≠ 0 := by
    rintro rfl
    exact hOneBound_24 _ hxh (funext fun c => by simp)
  have hr : r ≠ 0 := by
    rintro rfl
    exact hOneBound_31 _ hxh (funext fun c => by simp)
  obtain ⟨ε₁, hε₁, -, hsmooth⟩ := hsmImpl g M τ hτ
  obtain ⟨ε₂, hε₂, hchart, hHchart⟩ := hsmF g M τ hτ
  obtain ⟨f, hf⟩ := hjacImpl τ hτ
  obtain ⟨K, hK⟩ := matrixInProof_973 τ hτ z₁
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  let θ : CharZeroDerivationRankGermData g M → (arithmeticAbelianHeights g → ℂ) → ℂ :=
    fun c t => expInProof M (matrixInProof_77 τ t) c
  let F : CharZeroDerivationRankGermData g M → (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) → ℂ :=
    fun c p => expInProof_2 M (matrixInProof_77 τ p.1) p.2 c
  let Φ : (ℂ × ℂ) × ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ)) →
      CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ := fun w =>
    Sum.elim (w.1.1 • expInProof_4 M (matrixInProof_77 τ w.2.1))
      (w.1.2 • fun c => expInProof_2 M (matrixInProof_77 τ w.2.1) w.2.2 c)
  have hMatrixIdentity_41 : matrixInProof_77 τ 0 = τ := by simp [matrixInProof_77]
  have mvPowerSeriesConstantCoeff_4 : Φ ((s, r), (0, z₁)) =
      Sum.elim (s • expInProof_4 M τ) (r • fun c => expInProof_2 M τ z₁ c) := by
    simp only [Φ, hMatrixIdentity_41]
  have hdiff : ∀ c, HasFDerivAt (θ c) (fderiv ℂ (θ c) 0) 0 := fun c =>
    (((hsmooth c).contDiffAt (Metric.ball_mem_nhds 0 hε₁)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hHasFDerivAtIdentity_3 : ∀ c, HasFDerivAt (F c) (fderiv ℂ (F c) (0, z₁)) (0, z₁) := fun c =>
    (((hHchart c).contDiffAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨Metric.mem_ball_self hε₂, Set.mem_univ _⟩)).differentiableAt one_ne_zero).hasFDerivAt
  have hZImpl : ∀ c (u : Fin g → ℂ), fderiv ℂ (F c) (0, z₁) (0, u) =
      ∑ j, u j * fderiv ℂ (fun w => expInProof_2 M τ w c) z₁ (Pi.single j 1) := by
    intro c u
    have hinImpl : HasFDerivAt (fun w : Fin g → ℂ => ((0 : arithmeticAbelianHeights g → ℂ), w))
        ((0 : (Fin g → ℂ) →L[ℂ] (arithmeticAbelianHeights g → ℂ)).prod (ContinuousLinearMap.id ℂ _)) z₁ :=
      (hasFDerivAt_const _ z₁).prodMk (hasFDerivAt_id z₁)
    have hcomp := (hHasFDerivAtIdentity_3 c).comp z₁ hinImpl
    have heq : (F c ∘ fun w : Fin g → ℂ => ((0 : arithmeticAbelianHeights g → ℂ), w)) =
        fun w => expInProof_2 M τ w c := by
      funext w
      simp [F, hMatrixIdentity_41]
    rw [heq] at hcomp
    rw [hcomp.fderiv]
    simpa using singleIdentity_104
      ((fderiv ℂ (F c) (0, z₁)).comp ((0 : (Fin g → ℂ) →L[ℂ] (arithmeticAbelianHeights g → ℂ)).prod
        (ContinuousLinearMap.id ℂ _))) u
  have hNatDegreeLeG : HasFDerivAt Φ (ContinuousLinearMap.pi (Sum.elim
      (fun c => s • (fderiv ℂ (θ c) 0).comp ((ContinuousLinearMap.fst ℂ _ _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ)))) +
        θ c 0 • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ))))
      (fun c => r • (fderiv ℂ (F c) (0, z₁)).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ))) +
        F c (0, z₁) • (ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ))))))
      ((s, r), (0, z₁)) := by
    refine hasFDerivAt_pi.2 ?_
    have hpT : HasFDerivAt (fun w : (ℂ × ℂ) × ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ)) => w.2.1)
        ((ContinuousLinearMap.fst ℂ _ _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_snd.fst
    have hpP : HasFDerivAt (fun w : (ℂ × ℂ) × ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ)) => w.2)
        (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ)))
        ((s, r), (0, z₁)) := hasFDerivAt_snd
    have hpS : HasFDerivAt (fun w : (ℂ × ℂ) × ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ)) => w.1.1)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_fst.fst
    have hValueEqZero_17 : HasFDerivAt (fun w : (ℂ × ℂ) × ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ)) => w.1.2)
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_fst.snd
    rintro (c | c)
    · exact hpS.mul (HasFDerivAt.comp (g := θ c) (((s, r), (0, z₁)) :
        (ℂ × ℂ) × ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ))) (hdiff c) hpT)
    · exact hValueEqZero_17.mul (HasFDerivAt.comp (g := F c) (((s, r), (0, z₁)) :
        (ℂ × ℂ) × ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ))) (hHasFDerivAtIdentity_3 c) hpP)
  have hinj : Function.Injective (fderiv ℂ Φ ((s, r), (0, z₁))) := by
    rw [hNatDegreeLeG.fderiv, injective_iff_map_eq_zero]
    rintro ⟨⟨μ, ν⟩, v, u⟩ hvImpl
    have mulLeAdd : ∀ c, s * fderiv ℂ (θ c) 0 v + θ c 0 * μ = 0 := fun c => by
      simpa using congrFun hvImpl (Sum.inl c)
    have hFderivIdentity_9 : ∀ c, r * fderiv ℂ (F c) (0, z₁) (v, u) + F c (0, z₁) * ν = 0 := fun c => by
      simpa using congrFun hvImpl (Sum.inr c)
    let a : Option (arithmeticAbelianHeights g) → ℂ := fun t => t.elim μ fun p => s * (2 * Real.pi * I) * v p
    have ha : (Matrix.of fun b t : Option (arithmeticAbelianHeights g) =>
        t.elim (expInProof M τ (f b)) fun p => derivExp M τ (f b) p) *ᵥ a = 0 := by
      funext b
      have hValuePos_26 : θ (f b) 0 = expInProof M τ (f b) := by simp [θ, hMatrixIdentity_41]
      rw [Pi.zero_apply, ← mulLeAdd (f b), sumIdentity_367 (f b) (hdiff (f b)), hValuePos_26, mulVec,
        dotProduct, Fintype.sum_option, Finset.mul_sum, add_comm]
      simp only [of_apply, Option.elim, a]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have ha0 := Matrix.eq_zero_of_mulVec_eq_zero hf ha
    have hμ : μ = 0 := congrFun ha0 none
    have hv0Impl : v = 0 := funext fun p => by
      have := congrFun ha0 (some p)
      simpa [a, hs, Real.pi_ne_zero, I_ne_zero] using this
    subst hv0Impl
    let b : Option (Fin g) → ℂ := fun t => t.elim ν fun j => r * u j
    have hb : (Matrix.of fun e t : Option (Fin g) =>
        t.elim (expInProof_2 M τ z₁ (K e)) fun j =>
          fderiv ℂ (fun w => expInProof_2 M τ w (K e)) z₁ (Pi.single j 1)) *ᵥ b = 0 := by
      funext e
      have hF0 : F (K e) (0, z₁) = expInProof_2 M τ z₁ (K e) := by simp [F, hMatrixIdentity_41]
      rw [Pi.zero_apply, ← hFderivIdentity_9 (K e), hZImpl, hF0, mulVec, dotProduct, Fintype.sum_option,
        Finset.mul_sum, add_comm]
      simp only [of_apply, Option.elim, b]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have hb0Impl := Matrix.eq_zero_of_mulVec_eq_zero hK hb
    have hν : ν = 0 := congrFun hb0Impl none
    have hu0 : u = 0 := funext fun j => by
      have := congrFun hb0Impl (some j)
      simpa [b, hr] using this
    rw [hμ, hν, hu0]
    rfl
  have hcont : ContDiffOn ℂ 1 Φ (Set.univ ×ˢ (Metric.ball 0 (min ε₁ ε₂) ×ˢ Set.univ)) := by
    refine contDiffOn_pi.2 ?_
    rintro (c | c)
    · exact contDiffOn_fst.fst.mul ((hsmooth c).comp contDiffOn_snd.fst fun w hw =>
        Metric.ball_subset_ball (min_le_left _ _) hw.2.1)
    · exact contDiffOn_fst.snd.mul ((hHchart c).comp contDiffOn_snd fun w hw =>
        ⟨Metric.ball_subset_ball (min_le_right _ _) hw.2.1, Set.mem_univ _⟩)
  have hmaps : ∀ w ∈ Set.univ ×ˢ (Metric.ball (0 : arithmeticAbelianHeights g → ℂ) (min ε₁ ε₂) ×ˢ
      (Set.univ : Set (Fin g → ℂ))), Φ w ∈ zeroLocus ℂ (idealMvPolynomial_10 g M) := fun w hw =>
    zeroLocusInclusion g M ⟨matrixInProof_77 τ w.2.1,
      hchart _ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2.1) (min_le_right _ _)),
      w.2.2, w.1.1, w.1.2, rfl⟩
  have hdim : d ≤ Module.finrank ℂ ((ℂ × ℂ) × ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ))) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      cardIdentity_20, Fintype.card_fin]
    omega
  obtain ⟨O, hO, hOsub⟩ := zeroLocusInProof _ _ h d 𝒢 h𝒢 _ hdim Φ
    (Set.univ ×ˢ (Metric.ball 0 (min ε₁ ε₂) ×ˢ Set.univ)) ((s, r), (0, z₁))
    (isOpen_univ.prod (Metric.isOpen_ball.prod isOpen_univ))
    ⟨trivial, Metric.mem_ball_self hε, trivial⟩ hcont hinj hmaps (by rw [mvPowerSeriesConstantCoeff_4]; exact hxD)
  refine ⟨O, mvPowerSeriesConstantCoeff_4 ▸ hO, fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hOsub hy
  exact ⟨matrixInProof_77 τ w.2.1,
    hchart _ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2.1) (min_le_right _ _)),
    w.2.2, w.1.1, w.1.2, rfl⟩

theorem hprimeHclosed_3 : ArithmeticAbelianHeightsCondition_107 := by
  intro hprime htrImpl hjacImpl matrixInProof_973 hsmImpl hsmF hclosed hBallContinuousOn hdenseImpl hmcImpl zeroLocusInProof g
  obtain ⟨M₁, hM₁, hZeroLocus_2⟩ := hjacImpl g
  obtain ⟨M₂, hM₂, hprimeHdense_2⟩ := matrixInProof_973 g
  obtain ⟨M₃, hComputable, hSubfieldIdentity_5⟩ := hclosed g
  refine ⟨M₁ * M₂ * M₃, Nat.mul_pos (Nat.mul_pos hM₁ hM₂) hComputable,
    fun M hM hdvd x hx hχ hsecImpl => ?_⟩
  have hDvdTransIdentity : M₁ ∣ M := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hdvd
  have hDvdTransIdentity_2 : M₂ ∣ M := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hdvd
  have hDvdTransIdentity_9 : M₃ ∣ M := dvd_trans (dvd_mul_left _ _) hdvd
  obtain ⟨T, hT, hEvalGtInl⟩ := hχ
  obtain ⟨c₀, hc₀⟩ := hsecImpl
  have hP := hprime g M
  have heval : ∀ y : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ,
      eval y (rename Sum.inl (mvPolynomialInProof_24 T) * X (Sum.inr c₀)) =
        eval (fun c => y (Sum.inl c)) (mvPolynomialInProof_24 T) * y (Sum.inr c₀) := fun y => by
    rw [map_mul, eval_rename, eval_X]
    rfl
  have hRenameIdentity_2 : rename Sum.inl (mvPolynomialInProof_24 T) * X (Sum.inr c₀) ∉ idealMvPolynomial_10 g M :=
    fun hmem => mul_ne_zero hEvalGtInl hc₀ (by rw [← heval]; exact hx _ hmem)
  obtain ⟨d, 𝒢, h𝒢⟩ := hBallContinuousOn _ (idealMvPolynomial_10 g M) hP _ hRenameIdentity_2
  have hOneBound_24 : ∀ y : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ,
      eval y (rename Sum.inl (mvPolynomialInProof_24 T) * X (Sum.inr c₀)) ≠ 0 →
        (fun c => y (Sum.inl c)) ≠ 0 := fun y hy h0 => by
    apply hy
    rw [heval, h0, evalEqZero_51 hT, zero_mul]
  have hOneBound_31 : ∀ y : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ,
      eval y (rename Sum.inl (mvPolynomialInProof_24 T) * X (Sum.inr c₀)) ≠ 0 →
        (fun c => y (Sum.inr c)) ≠ 0 := fun y hy h0 => by
    apply hy
    rw [heval, show y (Sum.inr c₀) = 0 from congrFun h0 c₀, mul_zero]
  have hAlgebraMapNeNeEq : zeroLocus ℂ (idealMvPolynomial_10 g M) ∩ {y | eval (𝒢.imLmEqReLm y) 𝒢.metricStrictBound ≠ 0} ⊆
      matrixSiegel g M := by
    refine wSubsetK (isPreconnectedDistinct hmcImpl h𝒢) ?_ ?_ ?_
    · rintro y ⟨⟨-, hyDImpl⟩, hIsIntegralIdentity⟩
      obtain ⟨O, hO, hOSubsetK⟩ := zeroLocusSubsetMatrixSiegel hsmImpl hsmF zeroLocusInProof h𝒢 (dLeAdd htrImpl h𝒢)
        hOneBound_24 hOneBound_31 (hZeroLocus_2 M hM hDvdTransIdentity) (hprimeHdense_2 M hM hDvdTransIdentity_2) hIsIntegralIdentity hyDImpl
      exact ⟨O, hO, fun z hz => hOSubsetK ⟨hz.1.1, hz.2⟩⟩
    · rintro y ⟨⟨hyZ, hyDImpl⟩, hSubfieldIdentity_2⟩
      have hyh := (h𝒢.2.2.2.2.2.2.1 y hyZ hyDImpl).1
      rw [heval] at hyh
      exact hSubfieldIdentity_5 M hM hDvdTransIdentity_9 y hSubfieldIdentity_2 ⟨T, hT, left_ne_zero_of_mul hyh⟩
        ⟨c₀, right_ne_zero_of_mul hyh⟩
    · have hNeInProof : aeval 𝒢.coord 𝒢.metricStrictBound ∉ idealMvPolynomial_10 g M := h𝒢.2.2.2.1 _ h𝒢.2.2.1
      simp only [idealMvPolynomial_10, mem_vanishingIdeal_iff, not_forall] at hNeInProof
      obtain ⟨y, hIsIntegralIdentity, hy⟩ := hNeInProof
      refine ⟨y, ⟨zeroLocusInclusion g M hIsIntegralIdentity, ?_⟩, hIsIntegralIdentity⟩
      intro h0
      apply hy
      rw [aevalEqEval_12, evalIdentity_103]
      exact h0
  exact hSubfieldIdentity_5 M hM hDvdTransIdentity_9 x (closure_mono hAlgebraMapNeNeEq (hdenseImpl _ _ _ d 𝒢 hP h𝒢 hx)) ⟨T, hT, hEvalGtInl⟩
    ⟨c₀, hc₀⟩

end Arithmetic.AbelianHeights
