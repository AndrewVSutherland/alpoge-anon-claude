module

public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition6

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial Topology

variable {g : ℕ}

private theorem cardIdentity_20 (g : ℕ) : Fintype.card (arithmeticAbelianHeights g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv : Sym2 (Fin g) ≃ {p : Fin g × Fin g // p.1 ≤ p.2}),
    Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem matrixIdentity_289 (τ : Matrix (Fin g) (Fin g) ℂ) : matrixInProof_77 τ 0 = τ := by
  simp [matrixInProof_77]

private theorem continuousInProof_4 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => mvPolynomialInProof_21 F p.1 p.2 := by
  simp only [mvPolynomialInProof_21, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem surjOnInProof_4 {M : ℕ} {T : Finset (CharZeroDerivationRankGermData g M)}
    (hT : BijOnCondition M T) : T.Nonempty := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn
    (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun _ => by simp)
  exact ⟨c, hc⟩

private theorem zeroLocusInclusion_3 (g M : ℕ) :
    frameInProof_39 g M ⊆ zeroLocus ℂ (idealMvPolynomial_19 g M) :=
  fun x hx _ hp => (mem_vanishingIdeal_iff.1 hp) x hx

private theorem aevalEqEval_12 {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    aeval x p = eval x p :=
  rfl

private theorem evalIdentity_71 {ι : Type} {d : ℕ} (𝒢 : CoordMvPolynomialSepEqnData ι d) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval 𝒢.coord R) = eval (𝒢.imLmEqReLm x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]; rfl

private def frameInProof_83 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : ℂ × (arithmeticAbelianHeights g → ℂ)) : CharZeroDerivationRankGermData g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => w.1 * expInProof M (matrixInProof_77 τ w.2) c)
    (fun f => w.1 ^ arithmeticAbelianHeights_2 g * genFinsuppMembership M (matrixInProof_77 τ w.2) f)

private theorem singleEqMul_3 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {c : CharZeroDerivationRankGermData g M}
    {L : (arithmeticAbelianHeights g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => expInProof M (matrixInProof_77 τ t) c) L 0) (p : arithmeticAbelianHeights g) :
    L (Pi.single p 1) = 2 * Real.pi * I * derivExp M τ c p := by
  have hLogBound_36 : (fun t : ℂ => expInProof M (τ + t • matrixInProof_67 p) c) =
      (fun t => expInProof M (matrixInProof_77 τ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : arithmeticAbelianHeights g → ℂ) := by
    funext t
    simp [matrixInProof_77, Pi.single_apply, ite_smul]
  have h1 : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : arithmeticAbelianHeights g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : arithmeticAbelianHeights g → ℂ)
  have h2 : HasFDerivAt (fun t => expInProof M (matrixInProof_77 τ t) c) L
      ((fun t : ℂ => t • (Pi.single p 1 : arithmeticAbelianHeights g → ℂ)) 0) := by
    simpa using hL
  have hd := h2.comp_hasDerivAt (0 : ℂ) h1
  rw [← hLogBound_36] at hd
  have hMulNePiNeZero : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [derivExp, hd.deriv, mul_div_cancel₀ _ hMulNePiNeZero]

private theorem fderivEqSum_4 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {c : CharZeroDerivationRankGermData g M}
    (hθ : DifferentiableAt ℂ (fun t => expInProof M (matrixInProof_77 τ t) c) 0)
    (v : arithmeticAbelianHeights g → ℂ) :
    fderiv ℂ (fun t => expInProof M (matrixInProof_77 τ t) c) 0 v =
      ∑ p, v p * (2 * Real.pi * I * derivExp M τ c p) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← singleEqMul_3 hθ.hasFDerivAt p, ← smul_eq_mul, ← map_smul]
  congr 1
  ext q
  by_cases h : q = p
  · subst h; simp
  · simp [h]

private theorem injectiveFderiv_7 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {s : ℂ} (hs : s ≠ 0) {f : Frame g M} (hf : genFinsuppMembership M τ f ≠ 0)
    (hθ : ∀ c, DifferentiableAt ℂ (fun t => expInProof M (matrixInProof_77 τ t) c) 0)
    (hΦ : DifferentiableAt ℂ (frameInProof_83 M τ) (s, 0)) :
    Function.Injective (fderiv ℂ (frameInProof_83 M τ) (s, 0)) := by
  set L := fderiv ℂ (frameInProof_83 M τ) (s, 0)
  have hcomp : ∀ (c : CharZeroDerivationRankGermData g M) (u : ℂ × (arithmeticAbelianHeights g → ℂ)),
      L u (Sum.inl c) = s * ∑ p, u.2 p * (2 * Real.pi * I * derivExp M τ c p) +
        expInProof M τ c * u.1 := by
    intro c u
    have h1 : HasFDerivAt (fun w : ℂ × (arithmeticAbelianHeights g → ℂ) =>
        w.1 * expInProof M (matrixInProof_77 τ w.2) c)
        ((ContinuousLinearMap.proj (Sum.inl c)).comp L) (s, 0) :=
      hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inl c)
    have hd : HasFDerivAt (fun w : ℂ × (arithmeticAbelianHeights g → ℂ) =>
        expInProof M (matrixInProof_77 τ w.2) c)
        ((fderiv ℂ (fun t => expInProof M (matrixInProof_77 τ t) c) 0).comp
          (ContinuousLinearMap.snd ℂ ℂ (arithmeticAbelianHeights g → ℂ))) (s, 0) :=
      by
        have hsnd : HasFDerivAt (Prod.snd : ℂ × (arithmeticAbelianHeights g → ℂ) → arithmeticAbelianHeights g → ℂ)
            (ContinuousLinearMap.snd ℂ ℂ (arithmeticAbelianHeights g → ℂ)) (s, 0) := hasFDerivAt_snd
        have hIcoMembership : HasFDerivAt (fun t => expInProof M (matrixInProof_77 τ t) c)
            (fderiv ℂ (fun t => expInProof M (matrixInProof_77 τ t) c) 0)
            (Prod.snd ((s, 0) : ℂ × (arithmeticAbelianHeights g → ℂ))) := (hθ c).hasFDerivAt
        exact hIcoMembership.comp _ hsnd
    have h2 := (hasFDerivAt_fst (p := ((s, 0) : ℂ × (arithmeticAbelianHeights g → ℂ)))).mul hd
    have h3 := congrArg (fun A => A u) (h1.unique h2)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, matrixIdentity_289] at h3
    rw [h3, fderivEqSum_4 (hθ c)]
  have hMulNePiNeZero : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  set w : Option (arithmeticAbelianHeights g) → ℂ := fun t => t.elim u.1 fun p => s * (2 * Real.pi * I) * u.2 p
  have hdetImpl : (Matrix.of fun a t : Option (arithmeticAbelianHeights g) =>
      t.elim (expInProof M τ (f a)) fun p => derivExp M τ (f a) p).det ≠ 0 := hf
  have hMem_22 : (Matrix.of fun a t : Option (arithmeticAbelianHeights g) =>
      t.elim (expInProof M τ (f a)) fun p => derivExp M τ (f a) p) *ᵥ w = 0 := by
    funext a
    have h := hcomp (f a) u
    rw [hu] at h
    have hsum : ∑ p, derivExp M τ (f a) p * (s * (2 * Real.pi * I) * u.2 p) =
        s * ∑ p, u.2 p * (2 * Real.pi * I * derivExp M τ (f a) p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, w, Pi.zero_apply]
      at h ⊢
    linear_combination -h + hsum
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hdetImpl hMem_22
  refine Prod.ext (congrFun hw none) (funext fun p => ?_)
  have hp : s * (2 * Real.pi * I) * u.2 p = 0 := congrFun hw (some p)
  exact (mul_eq_zero.1 hp).resolve_left (mul_ne_zero hs hMulNePiNeZero)

private theorem zeroLocusInclusion_4 {M : ℕ}
    (matrixInProof_959 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∃ f : Frame g M, genFinsuppMembership M τ f ≠ 0)
    (hθ : MatrixSiegelCondition_5) (hW : MatrixSiegelCondition_50) (reflInProof_13 : IdealMvPolynomialCondition_15)
    {T : Finset (CharZeroDerivationRankGermData g M)} (hT : BijOnCondition M T) {d : ℕ}
    (𝒢 : CoordMvPolynomialSepEqnData (CharZeroDerivationRankGermData g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.EqnMonicCondition (idealMvPolynomial_19 g M) (rename Sum.inl (mvPolynomialInProof_24 T)))
    (hd : d ≤ g * (g + 1) / 2 + 1) {y : CharZeroDerivationRankGermData g M ⊕ Frame g M → ℂ}
    (hy : y ∈ frameInProof_39 g M) (hD : eval (𝒢.imLmEqReLm y) 𝒢.metricStrictBound ≠ 0) :
    ∃ O ∈ 𝓝 y, zeroLocus ℂ (idealMvPolynomial_19 g M) ∩ O ⊆ frameInProof_39 g M := by
  have hy0 := zeroLocusInclusion_3 g M hy
  have hh := (h𝒢.2.2.2.2.2.2.1 y hy0 hD).1
  obtain ⟨τ, hτ, s, rfl⟩ := hy
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := surjOnInProof_4 hT
    apply hh
    rw [eval_rename, mvPolynomialInProof_24, map_prod]
    exact Finset.prod_eq_zero hc (by simp)
  obtain ⟨ε₁, hε₁, hS₁, hC₁⟩ := hθ g M τ hτ
  obtain ⟨ε₂, hε₂, -, hC₂⟩ := hW g M τ hτ
  obtain ⟨f, hf⟩ := matrixInProof_959 τ hτ
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set V : Set (ℂ × (arithmeticAbelianHeights g → ℂ)) := Set.univ ×ˢ Metric.ball 0 ε
  have hV : IsOpen V := isOpen_univ.prod Metric.isOpen_ball
  have hw₀ : ((s, 0) : ℂ × (arithmeticAbelianHeights g → ℂ)) ∈ V := ⟨trivial, Metric.mem_ball_self hε⟩
  have hV₁ : ∀ w ∈ V, w.2 ∈ Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε₁ :=
    fun w hw => Metric.ball_subset_ball (min_le_left _ _) hw.2
  have hV₂ : ∀ w ∈ V, w.2 ∈ Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε₂ :=
    fun w hw => Metric.ball_subset_ball (min_le_right _ _) hw.2
  have hcone : ∀ w ∈ V, frameInProof_83 M τ w ∈ frameInProof_39 g M :=
    fun w hw => ⟨_, hS₁ w.2 (mem_ball_zero_iff.1 (hV₁ w hw)), w.1, rfl⟩
  have hsmooth : ContDiffOn ℂ 1 (frameInProof_83 M τ) V := by
    refine contDiffOn_pi.2 fun i => ?_
    cases i with
    | inl c =>
      exact contDiffOn_fst.mul ((hC₁ c).comp contDiffOn_snd hV₁)
    | inr f' =>
      exact (contDiffOn_fst.pow _).mul ((hC₂ f').comp contDiffOn_snd hV₂)
  have hball : Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε₁ ∈ 𝓝 0 :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁)
  have hθ₀ : ∀ c, DifferentiableAt ℂ (fun t => expInProof M (matrixInProof_77 τ t) c) 0 :=
    fun c => ((hC₁ c).differentiableOn one_ne_zero 0 (Metric.mem_ball_self hε₁)).differentiableAt
      hball
  have hΦ : DifferentiableAt ℂ (frameInProof_83 M τ) (s, 0) :=
    (hsmooth.differentiableOn one_ne_zero _ hw₀).differentiableAt (hV.mem_nhds hw₀)
  have hvalImpl : frameInProof_83 M τ (s, 0) = Sum.elim (fun c => s * expInProof M τ c)
      (fun f => s ^ arithmeticAbelianHeights_2 g * genFinsuppMembership M τ f) := by
    simp only [frameInProof_83, matrixIdentity_289]
  have hdim : d ≤ Module.finrank ℂ (ℂ × (arithmeticAbelianHeights g → ℂ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      cardIdentity_20]
    omega
  obtain ⟨O, hO, hOsub⟩ := reflInProof_13 _ _ _ d 𝒢 h𝒢 (ℂ × (arithmeticAbelianHeights g → ℂ)) hdim
    (frameInProof_83 M τ) V (s, 0) hV hw₀ hsmooth
    (injectiveFderiv_7 hs hf hθ₀ hΦ)
    (fun w hw => zeroLocusInclusion_3 g M (hcone w hw)) (by rwa [hvalImpl])
  rw [hvalImpl] at hO
  refine ⟨O, hO, fun z hz => ?_⟩
  obtain ⟨w, hw, hwz⟩ := hOsub hz
  rw [← hwz]
  exact hcone w hw

private theorem dLeAdd_3 (ihxInProof_5 : MvPolynomialFrameCondition_6) {M : ℕ}
    {h : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ} {d : ℕ}
    (𝒢 : CoordMvPolynomialSepEqnData (CharZeroDerivationRankGermData g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.EqnMonicCondition (idealMvPolynomial_19 g M) h) : d ≤ g * (g + 1) / 2 + 1 := by
  by_contra hlt
  have hle : g * (g + 1) / 2 + 2 ≤ d := by omega
  obtain ⟨R, hR, hRP⟩ := ihxInProof_5 g M fun i => 𝒢.coord (Fin.castLE hle i)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hle) R) (fun h0 => hR ?_) ?_
  · exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  · rw [aeval_rename]
    exact hRP

private theorem zeroLocusInclusion_2 {M : ℕ}
    (matrixInProof_959 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∃ f : Frame g M, genFinsuppMembership M τ f ≠ 0)
    (ihxInProof_5 : MvPolynomialFrameCondition_6) (hθ : MatrixSiegelCondition_5) (hW : MatrixSiegelCondition_50)
    (hClosureMembership : ∀ x ∈ closure (frameInProof_39 g M),
      (∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧
        eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T) ≠ 0) → x ∈ frameInProof_39 g M)
    (contDiffOnFst : PolynomialMvPolynomialCondition_6) (reflInProof_13 : IdealMvPolynomialCondition_15)
    {T : Finset (CharZeroDerivationRankGermData g M)} (hT : BijOnCondition M T) {d : ℕ}
    (𝒢 : CoordMvPolynomialSepEqnData (CharZeroDerivationRankGermData g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.EqnMonicCondition (idealMvPolynomial_19 g M) (rename Sum.inl (mvPolynomialInProof_24 T))) :
    zeroLocus ℂ (idealMvPolynomial_19 g M) ∩ {y | eval (𝒢.imLmEqReLm y) 𝒢.metricStrictBound ≠ 0} ⊆
      frameInProof_39 g M := by
  have hd := dLeAdd_3 ihxInProof_5 𝒢 h𝒢
  obtain ⟨hmonImpl, hirr, hD0, hind, -, hFeqImpl, hnum, hsurj, hsep⟩ := id h𝒢
  set MvPolynomialSubmoduleSubgroupData := {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.metricStrictBound ≠ 0 ∧ mvPolynomialInProof_21 𝒢.eqn p.1 p.2 = 0}
  have hconn : IsConnected MvPolynomialSubmoduleSubgroupData := contDiffOnFst d 𝒢.eqn 𝒢.metricStrictBound hmonImpl hirr hD0 hsep
  have : ConnectedSpace MvPolynomialSubmoduleSubgroupData := isConnected_iff_connectedSpace.1 hconn
  let inv : (Fin d → ℂ) × ℂ → CharZeroDerivationRankGermData g M ⊕ Frame g M → ℂ :=
    fun p i => mvPolynomialInProof_21 (𝒢.polynomialMvPolynomial_4 i) p.1 p.2 / eval p.1 𝒢.metricStrictBound
  have hinv : ∀ y ∈ zeroLocus ℂ (idealMvPolynomial_19 g M), eval (𝒢.imLmEqReLm y) 𝒢.metricStrictBound ≠ 0 →
      inv (𝒢.imLmEqReLm y, eval y 𝒢.sep) = y := by
    intro y hy hD
    funext i
    change mvPolynomialInProof_21 (𝒢.polynomialMvPolynomial_4 i) (𝒢.imLmEqReLm y) (eval y 𝒢.sep) / eval (𝒢.imLmEqReLm y) 𝒢.metricStrictBound = y i
    rw [← (hnum y hy hD).2 i, mul_div_cancel_left₀ _ hD]
  have hcov : ∀ p ∈ MvPolynomialSubmoduleSubgroupData, inv p ∈ zeroLocus ℂ (idealMvPolynomial_19 g M) ∧
      𝒢.imLmEqReLm (inv p) = p.1 := by
    rintro ⟨t, u⟩ ⟨hD, hF⟩
    obtain ⟨y, hy, hc, hs⟩ := hsurj t u hD hF
    subst hc hs
    rw [hinv y hy hD]
    exact ⟨hy, rfl⟩
  have hcont : Continuous fun p : MvPolynomialSubmoduleSubgroupData => inv p.1 :=
    continuous_pi fun i => ((continuousInProof_4 _).comp continuous_subtype_val).div
      ((MvPolynomial.continuous_eval _).comp (continuous_fst.comp continuous_subtype_val))
      fun p => p.2.1
  let S : Set MvPolynomialSubmoduleSubgroupData := {p | inv p.1 ∈ frameInProof_39 g M}
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun p hp => ?_
    have h1 : inv p.1 ∈ closure (frameInProof_39 g M) := hcont.closure_preimage_subset _ hp
    obtain ⟨hz, hc⟩ := hcov p.1 p.2
    have hh := (hnum _ hz (by rw [hc]; exact p.2.1)).1
    rw [eval_rename] at hh
    exact hClosureMembership _ h1 ⟨T, hT, hh⟩
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    obtain ⟨-, hc⟩ := hcov p.1 p.2
    obtain ⟨O, hO, hOsub⟩ := zeroLocusInclusion_4 matrixInProof_959 hθ hW reflInProof_13 hT 𝒢 h𝒢 hd hp
      (by rw [hc]; exact p.2.1)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hO] with q hq
    exact hOsub ⟨(hcov q.1 q.2).1, hq⟩
  have hNeInProof : S.Nonempty := by
    have hnot := hind 𝒢.metricStrictBound hD0
    simp only [idealMvPolynomial_19, mem_vanishingIdeal_iff, not_forall] at hnot
    obtain ⟨z, hz, hzDImpl⟩ := hnot
    rw [aevalEqEval_12, evalIdentity_71] at hzDImpl
    have hz0Impl := zeroLocusInclusion_3 g M hz
    refine ⟨⟨(𝒢.imLmEqReLm z, eval z 𝒢.sep), hzDImpl, hFeqImpl z hz0Impl⟩, ?_⟩
    change inv (𝒢.imLmEqReLm z, eval z 𝒢.sep) ∈ frameInProof_39 g M
    rw [hinv z hz0Impl hzDImpl]
    exact hz
  have hS : S = Set.univ := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left hNeInProof.ne_empty
  rintro y ⟨hy, hyDImpl⟩
  have hmem : (⟨(𝒢.imLmEqReLm y, eval y 𝒢.sep), hyDImpl, hFeqImpl y hy⟩ : MvPolynomialSubmoduleSubgroupData) ∈ S := hS ▸ Set.mem_univ _
  change inv (𝒢.imLmEqReLm y, eval y 𝒢.sep) ∈ frameInProof_39 g M at hmem
  rwa [hinv y hy hyDImpl] at hmem

theorem mulPosDvdTrans_4 : ArithmeticAbelianHeightsCondition_95 := by
  intro ihxInProof ihxInProof_5 continuousLinearMapInProof_3 hθ hW hMulDistinct_3 hCardConditionIdentity reflInProof_16 contDiffOnFst reflInProof_13 g
  obtain ⟨M₁, hM₁, matrixInProof_959⟩ := continuousLinearMapInProof_3 g
  obtain ⟨M₂, hM₂, hClosureMembership⟩ := hMulDistinct_3 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdivImpl x hx ⟨T, hT, hχ⟩ => ?_⟩
  have hDvdTransIdentity_11 := hClosureMembership M hM (dvd_trans (dvd_mul_left _ _) hdivImpl)
  refine hDvdTransIdentity_11 x ?_ ⟨T, hT, hχ⟩
  have hh : rename Sum.inl (mvPolynomialInProof_24 T) ∉ idealMvPolynomial_19 g M := by
    intro hmem
    have h0 := hx _ hmem
    rw [aevalEqEval_12, eval_rename] at h0
    exact hχ h0
  obtain ⟨d, 𝒢, h𝒢⟩ := hCardConditionIdentity _ _ (ihxInProof g M) _ hh
  exact closure_mono (zeroLocusInclusion_2
    (matrixInProof_959 M hM (dvd_trans (dvd_mul_right _ _) hdivImpl)) ihxInProof_5 hθ hW hDvdTransIdentity_11 contDiffOnFst reflInProof_13 hT 𝒢 h𝒢)
    (reflInProof_16 _ _ _ d 𝒢 (ihxInProof g M) h𝒢 hx)

end Arithmetic.AbelianHeights
