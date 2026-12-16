module

public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition9

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem matrixIdentity_289 (τ : Matrix (Fin g) (Fin g) ℂ) : matrixInProof_77 τ 0 = τ := by
  simp [matrixInProof_77]

private theorem singleIdentity_66 {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : (ι → ℂ) →L[ℂ] ℂ) (v : ι → ℂ) : D v = ∑ j, v j * D (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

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

private theorem elimMatrixEqMatrix (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M) :
    (fun w : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => elimMatrix M τ w (Sum.inl c)) =
      fun w => w.2.2.1 * expInProof M (matrixInProof_77 τ w.1) c := by
  funext w
  simp only [elimMatrix, elimInProof_13, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, expInProof_4]

private theorem elimMatrixEqMatrix_2 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M) :
    (fun w : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => elimMatrix M τ w (Sum.inr c)) =
      fun w => w.2.2.2 * expInProof_2 M (matrixInProof_77 τ w.1) w.2.1 c := by
  funext w
  simp only [elimMatrix, elimInProof_13, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]

private theorem contDiffOnElimMatrix {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ}
    (hC : ∀ c : CharZeroDerivationRankGermData g M, ContDiffOn ℂ 1
      (fun p : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) => expInProof_2 M (matrixInProof_77 τ p.1) p.2 c)
      (Metric.ball 0 ε ×ˢ Set.univ)) :
    ContDiffOn ℂ 1 (elimMatrix M τ) (Metric.ball 0 ε ×ˢ Set.univ) := by
  refine contDiffOn_pi.2 fun i => ?_
  have hs : ContDiffOn ℂ 1 (fun w : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.1)
      (Metric.ball 0 ε ×ˢ Set.univ) := by fun_prop
  have hr : ContDiffOn ℂ 1 (fun w : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.2)
      (Metric.ball 0 ε ×ˢ Set.univ) := by fun_prop
  cases i with
  | inl c =>
    rw [elimMatrixEqMatrix]
    have hmaps : Set.MapsTo
        (fun w : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, (0 : Fin g → ℂ)))
        (Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)))
        (Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
      fun w hw => ⟨hw.1, trivial⟩
    have hp : ContDiffOn ℂ 1
        (fun w : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, (0 : Fin g → ℂ)))
        (Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := by
      fun_prop
    have hθ : ContDiffOn ℂ 1 (fun w : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        expInProof M (matrixInProof_77 τ w.1) c)
        (Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
      by simpa only [Function.comp_def, expInProof] using (hC c).comp hp hmaps
    exact hs.mul hθ
  | inr c =>
    rw [elimMatrixEqMatrix_2]
    have hmaps : Set.MapsTo
        (fun w : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
        (Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)))
        (Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
      fun w hw => ⟨hw.1, trivial⟩
    have hp : ContDiffOn ℂ 1
        (fun w : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
        (Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := by
      fun_prop
    have hθ : ContDiffOn ℂ 1 (fun w : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        expInProof_2 M (matrixInProof_77 τ w.1) w.2.1 c)
        (Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
      by simpa only [Function.comp_def] using (hC c).comp hp hmaps
    exact hr.mul hθ

private theorem injectiveFderiv_3 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {z₀ : Fin g → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hC : ∀ c : CharZeroDerivationRankGermData g M, ContDiffOn ℂ 1
      (fun p : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) => expInProof_2 M (matrixInProof_77 τ p.1) p.2 c)
      (Metric.ball 0 ε ×ˢ Set.univ))
    {f : Frame g M} (hf : genFinsuppMembership M τ f ≠ 0)
    {J : Option (Fin g) → CharZeroDerivationRankGermData g M} (hJImpl : matrixElim M τ z₀ J ≠ 0) :
    Function.Injective (fderiv ℂ (elimMatrix M τ) (0, z₀, 1, 1)) := by
  set w₀ : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ := (0, z₀, 1, 1)
  have hopen : IsOpen (Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε ×ˢ
      (Set.univ : Set (Fin g → ℂ))) := Metric.isOpen_ball.prod isOpen_univ
  have hφ : ∀ (c : CharZeroDerivationRankGermData g M) (z : Fin g → ℂ), DifferentiableAt ℂ
      (fun p : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) => expInProof_2 M (matrixInProof_77 τ p.1) p.2 c)
      (0, z) := fun c z =>
    ((hC c).differentiableOn one_ne_zero _ ⟨Metric.mem_ball_self hε, trivial⟩).differentiableAt
      (hopen.mem_nhds ⟨Metric.mem_ball_self hε, trivial⟩)
  have hopenImpl : IsOpen (Metric.ball (0 : arithmeticAbelianHeights g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := Metric.isOpen_ball.prod isOpen_univ
  have hΦ : DifferentiableAt ℂ (elimMatrix M τ) w₀ :=
    ((contDiffOnElimMatrix hC).differentiableOn one_ne_zero _
      ⟨Metric.mem_ball_self hε, trivial⟩).differentiableAt
      (hopenImpl.mem_nhds ⟨Metric.mem_ball_self hε, trivial⟩)
  have hψ : ∀ c : CharZeroDerivationRankGermData g M,
      DifferentiableAt ℂ (fun t => expInProof M (matrixInProof_77 τ t) c) 0 := fun c => by
    have pairInProof_27 : DifferentiableAt ℂ (fun t : arithmeticAbelianHeights g → ℂ => (t, (0 : Fin g → ℂ))) 0 := by
      fun_prop
    have h := (hφ c 0).comp (0 : arithmeticAbelianHeights g → ℂ) pairInProof_27
    simpa only [Function.comp_def, id_eq, expInProof] using h
  set L := fderiv ℂ (elimMatrix M τ) w₀
  have hs : HasFDerivAt (fun w : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.1)
      (ContinuousLinearMap.fst ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (arithmeticAbelianHeights g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (arithmeticAbelianHeights g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).hasFDerivAt
  have hr : HasFDerivAt (fun w : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.2)
      (ContinuousLinearMap.snd ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (arithmeticAbelianHeights g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (arithmeticAbelianHeights g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).hasFDerivAt
  have htzImpl : HasFDerivAt (fun w : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
      ((ContinuousLinearMap.fst ℂ (arithmeticAbelianHeights g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
          ContinuousLinearMap.snd ℂ (arithmeticAbelianHeights g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))) w₀ :=
    ((ContinuousLinearMap.fst ℂ (arithmeticAbelianHeights g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
          ContinuousLinearMap.snd ℂ (arithmeticAbelianHeights g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))).hasFDerivAt
  have hL1Impl : ∀ (u : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) (c : CharZeroDerivationRankGermData g M),
      L u (Sum.inl c) = fderiv ℂ (fun t => expInProof M (matrixInProof_77 τ t) c) 0 u.1 +
        expInProof M τ c * u.2.2.1 := by
    intro u c
    have h1 := hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inl c)
    rw [elimMatrixEqMatrix] at h1
    have finsuppSingle_54 : HasFDerivAt (fun t => expInProof M (matrixInProof_77 τ t) c)
        (fderiv ℂ (fun t => expInProof M (matrixInProof_77 τ t) c) 0) w₀.1 := (hψ c).hasFDerivAt
    have hfst : HasFDerivAt (Prod.fst : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ → _)
        (ContinuousLinearMap.fst ℂ (arithmeticAbelianHeights g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ := hasFDerivAt_fst
    have hd0Impl := finsuppSingle_54.comp w₀ hfst
    have hd : HasFDerivAt (fun w : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        expInProof M (matrixInProof_77 τ w.1) c)
        ((fderiv ℂ (fun t => expInProof M (matrixInProof_77 τ t) c) 0).comp
          (ContinuousLinearMap.fst ℂ (arithmeticAbelianHeights g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))) w₀ := by
      simpa only [Function.comp_def] using hd0Impl
    have h3 := congrArg (fun A => A u) (h1.unique (hs.mul hd))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, w₀, matrixIdentity_289, one_mul] at h3
    rw [h3]
  have hL2 : ∀ (u : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) (c : CharZeroDerivationRankGermData g M),
      L u (Sum.inr c) = fderiv ℂ (fun p : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) =>
        expInProof_2 M (matrixInProof_77 τ p.1) p.2 c) (0, z₀) (u.1, u.2.1) +
        expInProof_2 M τ z₀ c * u.2.2.2 := by
    intro u c
    have h1 := hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inr c)
    rw [elimMatrixEqMatrix_2] at h1
    have hd0Impl := (hφ c z₀).hasFDerivAt.comp w₀ htzImpl
    have hd : HasFDerivAt (fun w : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        expInProof_2 M (matrixInProof_77 τ w.1) w.2.1 c)
        ((fderiv ℂ (fun p : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) =>
          expInProof_2 M (matrixInProof_77 τ p.1) p.2 c) (0, z₀)).comp
          ((ContinuousLinearMap.fst ℂ (arithmeticAbelianHeights g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
            (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
              ContinuousLinearMap.snd ℂ (arithmeticAbelianHeights g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)))) w₀ := by
      simpa only [Function.comp_def] using hd0Impl
    have h3 := congrArg (fun A => A u) (h1.unique (hr.mul hd))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.prod_apply, smul_eq_mul, w₀,
      matrixIdentity_289, one_mul] at h3
    rw [h3]
  have hz : ∀ c : CharZeroDerivationRankGermData g M, fderiv ℂ (fun z => expInProof_2 M τ z c) z₀ =
      (fderiv ℂ (fun p : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) =>
        expInProof_2 M (matrixInProof_77 τ p.1) p.2 c) (0, z₀)).comp
        (ContinuousLinearMap.inr ℂ (arithmeticAbelianHeights g → ℂ) (Fin g → ℂ)) := by
    intro c
    have h := (hφ c z₀).hasFDerivAt.comp z₀
      (ContinuousLinearMap.inr ℂ (arithmeticAbelianHeights g → ℂ) (Fin g → ℂ)).hasFDerivAt
    have he : (fun z => expInProof_2 M τ z c) =
        (fun p : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) =>
          expInProof_2 M (matrixInProof_77 τ p.1) p.2 c) ∘ Prod.mk (0 : arithmeticAbelianHeights g → ℂ) := by
      funext z
      simp [matrixIdentity_289]
    rw [he]
    exact h.fderiv
  have hMulNePiNeZero : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  set w : Option (arithmeticAbelianHeights g) → ℂ := fun t => t.elim u.2.2.1 fun p => 2 * Real.pi * I * u.1 p
  have hMem_22 : (Matrix.of fun a t : Option (arithmeticAbelianHeights g) =>
      t.elim (expInProof M τ (f a)) fun p => derivExp M τ (f a) p) *ᵥ w = 0 := by
    funext a
    have h := hL1Impl u (f a)
    rw [hu, singleIdentity_66] at h
    have hsum : ∑ p, u.1 p * fderiv ℂ (fun t => expInProof M (matrixInProof_77 τ t) (f a)) 0
        (Pi.single p 1) = ∑ p, derivExp M τ (f a) p * (2 * Real.pi * I * u.1 p) :=
      Finset.sum_congr rfl fun p _ => by rw [singleEqMul_3 (hψ (f a)).hasFDerivAt p]; ring
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, w, Pi.zero_apply]
      at h ⊢
    linear_combination -h - hsum
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hf hMem_22
  have hs0 : u.2.2.1 = 0 := congrFun hw none
  have ht0Impl : u.1 = 0 := funext fun p =>
    (mul_eq_zero.1 (congrFun hw (some p))).resolve_left hMulNePiNeZero
  set v : Option (Fin g) → ℂ := fun t => t.elim u.2.2.2 fun j => u.2.1 j
  have hOneBound_30 : (Matrix.of fun s t : Option (Fin g) =>
      t.elim (expInProof_2 M τ z₀ (J s)) fun j =>
        fderiv ℂ (fun w => expInProof_2 M τ w (J s)) z₀ (Pi.single j 1)) *ᵥ v = 0 := by
    funext a
    have h := hL2 u (J a)
    rw [hu, ht0Impl] at h
    have hlinImpl : fderiv ℂ (fun p : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) =>
        expInProof_2 M (matrixInProof_77 τ p.1) p.2 (J a)) (0, z₀) ((0 : arithmeticAbelianHeights g → ℂ), u.2.1) =
        ∑ j, fderiv ℂ (fun w => expInProof_2 M τ w (J a)) z₀ (Pi.single j 1) * u.2.1 j := by
      have e1 : fderiv ℂ (fun p : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) =>
          expInProof_2 M (matrixInProof_77 τ p.1) p.2 (J a)) (0, z₀) ((0 : arithmeticAbelianHeights g → ℂ), u.2.1) =
          fderiv ℂ (fun w => expInProof_2 M τ w (J a)) z₀ u.2.1 := by
        rw [hz (J a)]
        rfl
      rw [e1, singleIdentity_66]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, v, Pi.zero_apply]
      at h ⊢
    linear_combination -h - hlinImpl
  have hvImpl := Matrix.eq_zero_of_mulVec_eq_zero hJImpl hOneBound_30
  have hr0 : u.2.2.2 = 0 := congrFun hvImpl none
  have hz0Impl : u.2.1 = 0 := funext fun j => congrFun hvImpl (some j)
  exact Prod.ext ht0Impl (Prod.ext hz0Impl (Prod.ext hs0 hr0))

theorem mulPosDvdMulRight : ArithmeticAbelianHeightsCondition_242 := by
  intro continuousLinearMapInProof_3 continuousLinearMapInProof_4 flatAlgebraMap g
  obtain ⟨M₁, hM₁, hF⟩ := continuousLinearMapInProof_3 g
  obtain ⟨M₂, hM₂, hZImpl⟩ := continuousLinearMapInProof_4 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdvd τ z₀ hτ => ?_⟩
  obtain ⟨ε, hε, hS, hC⟩ := flatAlgebraMap g M τ hτ
  obtain ⟨f, hf⟩ := hF M hM ((dvd_mul_right M₁ M₂).trans hdvd) τ hτ
  obtain ⟨J, hJImpl⟩ := hZImpl M hM ((dvd_mul_left M₂ M₁).trans hdvd) τ hτ z₀
  exact ⟨ε, hε, hS, contDiffOnElimMatrix hC, injectiveFderiv_3 hε hC hf hJImpl⟩

end Arithmetic.AbelianHeights
