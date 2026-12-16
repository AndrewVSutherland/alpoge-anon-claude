import P.PureShimuraVarieties.SymplecticEmbeddings.ToBlocksExtendApply
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.SpanIsWeightedHomogeneous
import P.PureShimuraVarieties.SymplecticEmbeddings.FromBlocksCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.T.H
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.ThetaGaloisAction hiding matrixInProof_8 matrixInProof_6 zeroLocusGt
open AevalIdentityDenseConditionCondition AevalIdentityDenseConditionCondition.P
variable {g : ℕ}
theorem intermediateFieldGt (M : ℕ) {N : ℕ} (hN : 0 < N) : ∃ j : toLexInProof g M → toLexInProof g (M * N), ∀ τ i, spanBound (M * N) τ (j i) = spanBound M τ i :=
  ⟨fun i a => ⟨i a * N, Nat.mul_lt_mul_of_pos_right (i a).2 hN⟩, fun τ i => congrArg (SiegelModularVarieties.polynomialMvPolynomial τ) (funext fun a => by
    push_cast; exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hN.ne'))⟩
theorem tLeNatAbs {Q : ℕ} (q0 : (Q : ℚ) ≠ 0) {k t : ℤ} (h : k = 1 + 2 * Q ^ 2 * t) (y : Fin g ⊕ Fin g → ℤ) (l) :
    (((fromBlocks (k • 1) 0 0 1 *ᵥ y) l : ℤ) : ℚ) / Q = y l / Q + (Sum.elim (fun j => 2 * Q * t * y (.inl j)) 0 l : ℤ) := by
  rw [fromBlocks_mulVec, smul_mulVec, one_mulVec, one_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, h]
  obtain l | l := l
  · simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    push_cast
    field_simp
  · simp
theorem logBound_4 (base : SiegelModularVarieties.SubringBaseCondition) (g1 : FromBlocksUCondition) : logBound_19 := fun g => by
  classical
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  obtain ⟨M₁, m1, g1⟩ := g1 g
  refine ⟨_, Nat.mul_pos m0 m1, fun M hM hd τ hτ N hN => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM (dvd_of_mul_right_dvd hd)
  have LatticeSubmoduleCondition := Nat.mul_pos hM hN
  obtain ⟨-, finiteSet, b'⟩ := H _ LatticeSubmoduleCondition ((dvd_of_mul_right_dvd hd).mul_right N)
  replace g1 := g1 _ LatticeSubmoduleCondition ((dvd_of_mul_left_dvd hd).mul_right N)
  obtain ⟨j, hj⟩ := intermediateFieldGt (g := g) M hN
  generalize M * N = Q at *
  have q0 : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 LatticeSubmoduleCondition.ne'
  have q1Impl : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 LatticeSubmoduleCondition.ne'
  refine ⟨((Polynomial.nthRoots (8 * Q ^ 2) (1 : ℂ)).toFinset ×ˢ (.univ : Finset (toLexInProof g Q × toLexInProof g Q))).image fun p =>
    p.1 * (spanBound Q τ p.2.1 / spanBound Q τ p.2.2), Finset.card_image_le.trans ?_, fun σ f ⟨c, c0, e⟩ i i' => ?_⟩
  · rw [Finset.card_product, show 8 * Q ^ (4 * g + 2) = 8 * Q ^ 2 * (Q ^ (g + g) * Q ^ (g + g)) by ring]
    exact Nat.mul_le_mul ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)) (by simp)
  obtain ⟨τ', u, mk, k, hu, hk⟩ := g1 σ τ hτ
  obtain ⟨t, ht⟩ := expIdentity_7 (hk.symm.trans (f _ (K.powEqOne_10 1 (by push_cast; field_simp))))
  replace ht : k = 1 + 2 * Q ^ 2 * t := by
    field_simp at ht
    exact_mod_cast ht
  obtain ⟨a, a0, v⟩ := mk.val
  replace v : ∀ i, σ (spanBound Q τ i) = a * spanBound Q τ' i := fun i => (v Q _ (by positivity) dvd_rfl fun l => (i l : ℕ)).trans (by
    rw [hu, show (fun l => (((fromBlocks (k • 1) 0 0 1 *ᵥ fun l => ((i l : ℕ) : ℤ)) l : ℤ) : ℚ) / Q) = fun l => ((i l : ℕ) : ℚ) / Q +
      (Sum.elim (fun j => 2 * Q * t * (i (.inl j) : ℕ)) 0 l : ℤ) from funext (tLeNatAbs q0 ht _), addEqInl, mulOneMulRightCancelEq (b := 0) (∑ j, -(t * (i (.inr j) : ℕ) * (i (.inl j) : ℕ))) (by
          simp only [Finset.sum_div, Int.cast_sum, zero_add]
          exact Finset.sum_congr rfl fun j _ => by simp; field_simp), oneIdentity, one_mul, spanBound])
  obtain ⟨γ, -, rfl⟩ := b.sep τ hτ τ' mk.tgt ⟨c / a, div_ne_zero c0 a0, funext fun i => by
    have := congrFun e i
    rw [Function.comp_apply, ← hj, v, hj] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a0, mul_comm]; exact this⟩
  obtain ⟨π, ζ, z1Impl, -, z2Impl⟩ := b'.mono γ
  obtain ⟨s, -, z2Impl⟩ := z2Impl τ hτ
  obtain ⟨l, hl⟩ := valueNeZero_55 b' mk.tgt
  have s0 : s ≠ 0 := fun z => hl (by rw [← π.apply_symm_apply l, z2Impl, z, zero_mul, zero_mul])
  refine Finset.mem_image.2 ⟨(ζ (π.symm i) / ζ (π.symm i'), π.symm i, π.symm i'), Finset.mem_product.2 ⟨Multiset.mem_toFinset.2
    ((Polynomial.mem_nthRoots (by positivity)).2 (by rw [div_pow, z1Impl, z1Impl, div_one])), Finset.mem_univ _⟩, ?_⟩
  rw [map_div₀, v, v, mul_div_mul_left _ _ a0, div_mul_div_comm, ← mul_div_mul_left _ _ s0, ← mul_assoc, ← mul_assoc, ← z2Impl, ← z2Impl,
    π.apply_symm_apply, π.apply_symm_apply]
theorem cardLeExp_9 {R n : ℕ} (l : R ≤ n) (n0 : 0 < n) : (Fintype.card (Option (toLexInProof g R)) : ℝ) ≤ Real.exp ((2 * g + 1) * n) := by
  have a := (pow_le_pow_left₀ R.cast_nonneg (Nat.cast_le.2 l) _).trans (powLeExp_5 n (g + g))
  have b := Real.one_le_exp (x := (g + g : ℕ) * n) (by positivity)
  have c := Real.add_one_le_exp (n : ℝ)
  have d : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n0
  rw [show (2 * g + 1 : ℝ) * n = (g + g : ℕ) * n + n by push_cast; ring, Real.exp_add]
  simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, Nat.cast_succ, Nat.cast_pow]
  nlinarith
theorem hlpImpl (σ : ℂ ≃+* ℂ) {x y s : ℂ} (h : σ (s * y) = s * y) (n : y ≠ 0) : 2 ^ g * (s * y) * σ (x / y) = σ (2 ^ g * s * x) := by
  rw [show 2 ^ g * s * x = 2 ^ g * (s * y) * (x / y) by field_simp, map_mul, map_mul σ (2 ^ g), h, map_pow, map_ofNat]
theorem detIdentity_2 {M Q : ℕ} {τ : Pt g} {s : ℂ} {B : ℝ} (l : M ≤ Q) (LatticeSubmoduleCondition : 0 < Q) (hB : 0 ≤ B) (s0 : s ≠ 0) (hs : ∀ i, PowLePowRightOneLeTwoCondition B (s * spanBound M τ i))
    (a : ForAllDataInProof (2 ^ g * s) (6 * g + B) τ) {i₀ j₀} (e : spanBound Q τ j₀ = spanBound M τ i₀) (n0 : spanBound M τ i₀ ≠ 0) {T : Finset ℂ}
    (c : T.card ≤ 8 * Q ^ (4 * g + 2)) (o : ∀ σ : ℂ ≃+* ℂ, (∀ z, z ^ (2 * Q ^ 2) = 1 → σ z = z) → IdealIndRenameBindData (spanBound M τ) (σ ∘ spanBound M τ) → ∀ i j,
      σ (spanBound Q τ i / spanBound Q τ j) ∈ T) : ∃ κ : K.FractionRingMvPolynomialCarrier, κ.Q = Q ∧ intermediateFieldAlgebraicNumbers_2 (Real.exp ((14 * g + 13) * (2 * Q ^ 2 : ℕ) + B) - 1) κ.K ∧
        K.ForAllDataInProof (2 ^ g * s) (6 * g + B) τ := by
  classical
  have n1 : Q ≤ 2 * Q ^ 2 := by nlinarith
  have n2Impl := LatticeSubmoduleCondition.trans_le n1
  have : NeZero (2 * Q ^ 2) := ⟨n2Impl.ne'⟩
  have p := isPrimitiveRoot_exp _ n2Impl.ne'
  have u := castZeroMapZeroEq n2Impl p.pow_eq_one
  have c1 := cardLeExp_9 (g := g) (l.trans n1) n2Impl
  have c2 := cardLeExp_9 (g := g) n1 n2Impl
  have toNNRealSubmodule : (Q : ℝ) ≤ (2 * Q ^ 2 : ℕ) := Nat.cast_le.2 n1
  have powBoundInProof_3 : (1 : ℝ) ≤ (2 * Q ^ 2 : ℕ) := Nat.one_le_cast.2 n2Impl
  replace p := fun z => p.eq_pow_of_pow_eq_one (ξ := z)
  generalize exp (2 * Real.pi * I / (2 * Q ^ 2 : ℕ)) = ζ, ((2 * Q ^ 2 : ℕ) : ℝ) = n at *
  have g0Impl : (0 : ℝ) ≤ g := g.cast_nonneg
  have g1 := mul_le_mul_of_nonneg_left powBoundInProof_3 g0Impl
  have g2 := mul_le_mul_of_nonneg_left toNNRealSubmodule g0Impl
  obtain ⟨L, l1, l2Impl⟩ := expMembership_4 (B := (2 * g + 1) * n + (B + n) + (10 * g + 10) * n) (f := fun o : Option (toLexInProof g Q) =>
    o.elim ζ fun i => 2 ^ g * s * spanBound Q τ i) .univ (fun i _ => i.rec (mono u (by linarith)) fun i => AevalIdentityDenseConditionCondition.P.fixedFieldMemIcc (f := fun o : Option (toLexInProof g M) =>
      o.elim ζ fun i => s * spanBound M τ i) (W.ConsInjectiveIffLinearIndependentTheory.mono (a _) (by linarith)) (Option.rec (mono u (by linarith)) fun i =>
        mono (hs i) (by linarith)) (by linarith) (by linarith) (by linarith) c1 (T.image (2 ^ g * (s * spanBound M τ i₀) * ·))
      ((Nat.cast_le.2 (Finset.card_image_le.trans c)).trans (by
        rw [Nat.cast_mul, Nat.cast_pow]
        refine (mul_le_mul (show _ ≤ Real.exp 8 by linarith [Real.add_one_le_exp 8, Nat.cast_ofNat (R := ℝ) (n := 8)]) (powLeExp_5 Q _)
          (by positivity) (by positivity)).trans ((Real.exp_add _ _).ge.trans (Real.exp_le_exp.2 ?_))
        push_cast; linarith)) fun σ f => Finset.mem_image.2 ⟨_, o σ (fun z h => by
          obtain ⟨k, -, rfl⟩ := p z h
          exact (map_pow σ ζ k).trans (congrArg (· ^ k) (f none))) ⟨s / σ s, div_ne_zero s0 ((map_ne_zero σ).2 s0), funext fun i => by
            rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff ((map_ne_zero σ).2 s0), mul_comm]
            exact (map_mul σ _ _).symm.trans (f (some i))⟩ i j₀, by
          rw [e]; exact hlpImpl σ (f (some i₀)) n0⟩) (by linarith) (by linarith) c2
  exact ⟨⟨L, Q, fun z h => let ⟨k, _, e⟩ := p z h; e ▸ pow_mem (l2Impl none (Finset.mem_univ _)) k⟩, rfl,
    l1.mono (le_of_eq (by congr 2; ring)), K.all (κ := _) LatticeSubmoduleCondition a fun i => l2Impl (some i) (Finset.mem_univ _)⟩
theorem polynomialMvPolynomial (base : SiegelModularVarieties.SubringBaseCondition) (logBound_4 : logBound_19) : AevalIdentityDenseConditionCondition.CardConditionSpanBoundCondition := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  obtain ⟨M₁, m1, logBound_4⟩ := logBound_4 g
  refine ⟨_, Nat.mul_pos m0 m1, fun M hM hd => ⟨15 * g + 8 * g * M ^ 2 + 2 + 4 + ((14 * g + 13) * (8 * M ^ 4) + 1 + 8),
    fun τ hτ B N hB hN ⟨_, s, s0, hs⟩ => ?_⟩⟩
  obtain ⟨T, c, o⟩ := logBound_4 M hM (dvd_of_mul_left_dvd hd) τ hτ (2 * N ^ 4 * M) (by positivity)
  replace hd := dvd_of_mul_right_dvd hd
  obtain ⟨⟨m, hm⟩, 𝒯, b⟩ := H M hM hd
  obtain ⟨m', finiteSet, b'⟩ := H (M * N) (by positivity) (hd.mul_right N)
  have a : ForAllDataInProof (2 ^ g * s) (6 * g + B) τ := by
    obtain rfl : M = 2 * (2 * m) := by omega
    exact all (MumfordTateBounds.jSquaredOneApply coefficientNormInProof_2 base (MumfordTateBounds.inrLeCard coefficientNormInProof_2)) hτ (by omega) s0 fun i => (hs i).toLexIdentity
  have s1 : 2 ^ g * s ≠ 0 := by simp [s0]
  have x2Impl : 2 ≤ B + N + 2 := by have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith
  have valuationLePow : 3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * (6 * g + B) ≤ (B + N + 2) ^ (15 * g + 8 * g * M ^ 2 + 2 + 4) := by
    refine le_trans ?_ (starRingEndEqPadicAlgCl _ 4 x2Impl)
    have h1 := le_self_pow₀ (one_le_two.trans x2Impl) four_ne_zero
    have h2 := pow_le_pow_left₀ N.cast_nonneg (show (N : ℝ) ≤ B + N + 2 by linarith) 4
    have h3 : (0 : ℝ) ≤ N := N.cast_nonneg
    generalize (B + N + 2) ^ 4 = y at h1 h2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ g * M ^ 2 by positivity),
      mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ g by positivity),
      mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ g by positivity)]
  obtain ⟨i₀, n0⟩ := valueNeZero_55 b hτ
  obtain ⟨j, hj⟩ := intermediateFieldGt (g := g) M (N := 2 * N ^ 4 * M) (by positivity)
  obtain ⟨κ, hQ, fd, a⟩ := detIdentity_2 (Nat.le_mul_of_pos_right M (by positivity)) (by positivity) hB s0 hs a (hj τ i₀) n0 c o
  replace hQ : κ.Q = 2 * N ^ 4 * M ^ 2 := hQ.trans (by ring)
  have mono : ∀ {x β}, K.PowLePowRightOneLeTwoCondition β x → β ≤ (B + N + 2) ^ (15 * g + 8 * g * M ^ 2 + 2 + 4) → PowLePowRightOneLeTwoCondition ((B + N + 2) ^ (15 * g + 8 * g * M ^ 2 + 2 + 4 +
      ((14 * g + 13) * (8 * M ^ 4) + 1 + 8))) x := fun h l => .subringLinearMap (W.ConsInjectiveIffLinearIndependentTheory.mono h.1 (l.trans (pow_le_pow_right₀ (one_le_two.trans x2Impl)
    le_self_add))) fd h.2 (sub_le_sub_right (Real.exp_le_exp.2 (le_trans (by
      have h1 := le_self_pow₀ (one_le_two.trans x2Impl) (n := 8) (by omega)
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ N.cast_nonneg (show (N : ℝ) ≤ B + N + 2 by linarith) 8)
        (show (0 : ℝ) ≤ (14 * g + 13) * (8 * M ^ 4) by positivity)
      have h3 : (0 : ℝ) ≤ N := N.cast_nonneg
      generalize (B + N + 2) ^ 8 = y at h1 h2
      push_cast
      linarith) ((starRingEndEqPadicAlgCl _ 8 x2Impl).trans (pow_le_pow_right₀ (one_le_two.trans x2Impl) le_add_self)))) 1)
  refine ⟨⟨Function.ne_iff.2 (valueNeZero_55 b' hτ), _, s1, fun i => mono (a _ (fun l => (i l : ℕ) * (2 * N ^ 3 * M)) fun l => by
    rw [hQ]; push_cast; field_simp) (le_trans ?_ valuationLePow)⟩, fun α hα hn => ?_⟩
  · have : (0 : ℝ) ≤ 3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + (6 * g + B) := by positivity
    linarith
  · obtain ⟨s', h0, h1⟩ := K.totalDegreeEqAeval b hM hN hτ s1 a hQ hα hn
    obtain ⟨i, hi⟩ := valueNeZero_55 b (toRIdentity zmultiplesInProof hα hτ).1
    exact ⟨Function.ne_iff.2 ⟨.inl i, pow_ne_zero 2 hi⟩, s', h0, fun i => mono (h1 i) valuationLePow⟩
end PureShimura.InvariantKernel.T.H
