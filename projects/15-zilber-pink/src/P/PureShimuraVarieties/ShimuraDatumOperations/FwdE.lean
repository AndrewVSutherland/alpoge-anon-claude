import P.SiegelThetaBounds.ThetaCharacteristics.Submodule

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace colIdentityMemValuationSubring

theorem algebraicIndependentGtIdeal {ι : Type} (P : (ι → ℤ) → Prop) (h : ∀ n, P n → ∃ m, P m ∧ ∀ i, n i = 2 * m i) (n : ι → ℤ)
    (hn : P n) (i : ι) : n i = 0 := by
  have k : ∀ k : ℕ, ∀ n, P n → (2 : ℤ) ^ k ∣ n i := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro n hn
      obtain ⟨m, hm, e⟩ := h n hn
      rw [e, pow_succ']; exact mul_dvd_mul_left 2 (ih m hm)
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (k (n i).natAbs n hn) ?_
  rw [Int.natAbs_pow]; exact Nat.lt_two_pow_self

theorem c3Impl (castMulVecLin : MatrixCoreConditionCondition_2) : fEqFinrank := by
  intro g u zModIdentity inv U U' k
  refine ⟨?_, fun hGt_10 k' N hN A hA => ?_, fun N hN A hA => ?_⟩
  · let b := Module.finBasis ℚ U
    choose D hD A eA using fun i => integrableGtMeasure (b i : matrixSymplecticGroup g ℚ)
    choose l hl using fun i => LinearMap.exists_extend (b.coord i)
    choose F hF r hr using fun i => derivationEqSum_4 (l i)
    have filterIdentity : 0 < 2 * ∏ i, F i * D i := Nat.mul_pos two_pos (Finset.prod_pos fun i _ => Nat.mul_pos (hF i) (hD i))
    choose B hB cBImpl using fun i => k _ filterIdentity (A i) (eA i ▸ U.smul_mem _ (b i).2)
    obtain ⟨v, hvImpl⟩ := inv _ filterIdentity
    have z := algebraicIndependentGtIdeal (fun n => ∑ i, n i • B i = 0) fun n hn => by
      have c : CoreCondition (2 * ∏ i, F i * D i) (∑ i, n i • A i) 0 := by
        have e := matrixIff.1 (coreCondition_36 hvImpl)
        have e' := congrArg (fun z => fractionRingAlgebraMap (2 * ∏ i, F i * D i) (v * (z * u (2 * ∏ i, F i * D i)))) hn
        have e'' := fun i => matrixIff.1 (cBImpl i)
        rw [matrixIff]
        simp only [map_mul, map_one, map_sum, map_zsmul, map_zero, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
          mul_smul_comm, zero_mul, mul_zero] at e e' e'' ⊢
        simpa only [← e'', ← mul_assoc, e, one_mul] using e'
      obtain ⟨Z, hZImpl⟩ := bIdentity_15 c
      have ev : ∀ i, ∃ m, n i = 2 * m := fun i => by
        obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun i => F i * D i) (Finset.mem_univ i)
        have e := congrArg (fun z => l i (derivationInProof z)) hZImpl
        have lb : ∀ j, l i (b j : matrixSymplecticGroup g ℚ) = if j = i then 1 else 0 := fun j => by
          have := LinearMap.congr_fun (hl i) (b j)
          simpa [Finsupp.single_apply] using this
        simp only [derivationIdentity_34, mapApplyMatrixEq, eA, map_sum, map_smul, lb, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, ht] at e
        refine ⟨t * ∑ p, r i p * Z p.1 p.2, Int.cast_injective (α := ℚ) ?_⟩
        rw [Int.cast_mul, Int.cast_mul, ← hr i Z]
        refine mul_right_cancel₀ (Nat.cast_ne_zero.2 (hD i).ne') ?_
        rw [e]; push_cast; ring
      choose m hm using ev
      refine ⟨m, ?_, hm⟩
      simp only [hm, mul_smul, ← Finset.smul_sum] at hn
      exact (smul_eq_zero.1 hn).resolve_left two_ne_zero
    have li : LinearIndependent ℚ fun i => (⟨derivationInProof (B i), hB i⟩ : U') := by
      refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
      obtain ⟨E, hE, n, hn⟩ := cardIdentityEqSingle c
      have hc' : ∑ i, c i • derivationInProof (B i) = 0 := by simpa using congrArg Subtype.val hc
      have := z n (injectiveInProof_6 (by
        simp only [derivationIdentity_34, mapApplyMatrixEq, ← hn, mul_smul, ← Finset.smul_sum, hc', smul_zero]
        ext i j; simp [derivationInProof])) i
      have e := hn i
      rw [this, Int.cast_zero] at e
      exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 hE.ne')
    simpa using li.fintype_card_le_finrank
  · have : ∀ K, ∃ v, 0 < K → CoreCondition K (u K * v) 1 := fun K => by
      by_cases h : 0 < K
      · exact (inv K h).imp fun _ a _ => a
      · exact ⟨0, fun a => absurd a h⟩
    choose v hvImpl using this
    obtain ⟨D, hD, h⟩ := isOpenMemTarget castMulVecLin {(LinearMap.id, U'), (LinearMap.id, hGt_10)} (fun K => u K * A * v K) (by
      rintro _ (rfl | rfl)
      · exact ⟨1, one_pos, fun K hK => let ⟨_, a, b⟩ := k K hK A hA; existsLinearMap (hvImpl K hK) a b⟩
      · exact ⟨1, one_pos, fun K hK => let ⟨_, a, b⟩ := k' K hK A hA; existsLinearMap (hvImpl K hK) a b⟩)
    obtain ⟨C, hC, mvPolynomialBound⟩ := h N hN
    exact ⟨C, ⟨hC _ (Or.inl rfl), hC _ (Or.inr rfl)⟩,
      pNeNatDegree_2 zModIdentity (Nat.mul_pos hD hN) (Dvd.intro_left D rfl) (hvImpl _ (Nat.mul_pos hD hN)) mvPolynomialBound⟩
  · have key : ∀ Y ∈ Submodule.span ℚ {C | ∃ A ∈ U, ∃ B ∈ U, C = A * B - B * A}, ∃ D : ℕ, 0 < D ∧ ∃ Y₀,
        derivationInProof Y₀ = (D : ℚ) • Y ∧ ∀ K, 0 < K → ∃ C, derivationInProof C ∈ Submodule.span ℚ {C | ∃ A ∈ U', ∃ B ∈ U', C = A * B - B * A} ∧
          CoreCondition K (u K * Y₀) (C * u K) := by
      intro Y hY
      induction hY using Submodule.span_induction with
      | mem Y hY =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hY
        obtain ⟨D, hD, a₀, singleIdentity⟩ := integrableGtMeasure a
        obtain ⟨E, hE, b₀, evalIdentity⟩ := integrableGtMeasure b
        refine ⟨D * E, Nat.mul_pos hD hE, a₀ * b₀ - b₀ * a₀, ?_, fun K hK => ?_⟩
        · simp only [derivationIdentity_5, mulIdentity_12, singleIdentity, evalIdentity, mul_smul_comm, smul_mul_assoc, smul_smul, smul_sub, Nat.cast_mul,
            mul_comm (E : ℚ) D]
        · obtain ⟨a', ha', caImpl⟩ := k K hK a₀ (singleIdentity ▸ U.smul_mem _ ha)
          obtain ⟨b', hb', cbImpl⟩ := k K hK b₀ (evalIdentity ▸ U.smul_mem _ hb)
          refine ⟨a' * b' - b' * a', Submodule.subset_span ⟨_, ha', _, hb', by rw [derivationIdentity_5, mulIdentity_12, mulIdentity_12]⟩, ?_⟩
          rw [matrixIff] at *
          simp only [map_mul, map_sub, mul_sub, sub_mul] at *
          rw [← mul_assoc, ← mul_assoc, caImpl, cbImpl, mul_assoc, mul_assoc, caImpl, cbImpl, mul_assoc, mul_assoc]
      | zero => exact ⟨1, one_pos, 0, by ext i j; simp [derivationInProof], fun K _ =>
          ⟨0, by rw [show derivationInProof (0 : matrixSymplecticGroup g ℤ) = 0 by ext i j; simp [derivationInProof]]; exact Submodule.zero_mem _, by
            rw [mul_zero, zero_mul]; exact coreCondition_2 _ _⟩⟩
      | add a b _ _ ha hb =>
        obtain ⟨D, hD, a₀, singleIdentity, ha⟩ := ha
        obtain ⟨E, hE, b₀, evalIdentity, hb⟩ := hb
        refine ⟨D * E, Nat.mul_pos hD hE, (E : ℤ) • a₀ + (D : ℤ) • b₀, ?_, fun K hK => ?_⟩
        · simp only [derivationIdentity_9, mapApplyMatrixEq, singleIdentity, evalIdentity, smul_smul, smul_add, Nat.cast_mul, Int.cast_natCast,
            mul_comm (E : ℚ) D]
        · obtain ⟨a', ha', caImpl⟩ := ha K hK
          obtain ⟨b', hb', cbImpl⟩ := hb K hK
          refine ⟨(E : ℤ) • a' + (D : ℤ) • b', ?_, ?_⟩
          · rw [derivationIdentity_9, mapApplyMatrixEq, mapApplyMatrixEq]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha') (Submodule.smul_mem _ _ hb')
          · rw [matrixIff] at *
            simp only [map_mul, map_add, map_zsmul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at *
            rw [caImpl, cbImpl]
      | smul q a _ ha =>
        obtain ⟨D, hD, a₀, singleIdentity, ha⟩ := ha
        refine ⟨D * q.den, Nat.mul_pos hD q.den_pos, q.num • a₀, ?_, fun K hK => ?_⟩
        · rw [mapApplyMatrixEq, singleIdentity, smul_smul, smul_smul, ← Rat.mul_den_eq_num]; congr 1; push_cast; ring
        · obtain ⟨a', ha', caImpl⟩ := ha K hK
          refine ⟨q.num • a', by rw [mapApplyMatrixEq]; exact Submodule.smul_mem _ _ ha', ?_⟩
          rw [matrixIff] at *
          simp only [map_mul, map_zsmul, mul_smul_comm, smul_mul_assoc] at *
          rw [caImpl]
    obtain ⟨D, hD, Y₀, e, h⟩ := key _ hA
    obtain rfl : Y₀ = (D : ℤ) • A := injectiveInProof_6 (by rw [e, mapApplyMatrixEq, Int.cast_natCast])
    have p := Nat.mul_pos hD hN
    obtain ⟨C, hC, mvPolynomialBound⟩ := h _ p
    obtain ⟨v, hvImpl⟩ := inv _ p
    obtain ⟨B, rfl, hB⟩ := mvPolynomialEqTotalDegree hD (coreCondition (Dvd.intro N rfl) hvImpl) mvPolynomialBound
    rw [mapApplyMatrixEq, Int.cast_natCast] at hC
    have c := zModIdentity N _ p (Dvd.intro_left D rfl)
    exact ⟨B, aMemU_2 hD hC, coreCondition_3 (matrixIffMulAssoc c (coreCondition_2 _ _))
      (coreCondition_3 hB (matrixIffMulAssoc (coreCondition_2 _ _) (coreCondition_4 c)))⟩

theorem addEqMul (a b : ℂ) : ex (a + b) = ex a * ex b := by unfold ex; rw [mul_add, Complex.exp_add]
theorem mulEqPow (n : ℤ) : ex n = 1 := by unfold ex; rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I n

theorem constantCoeffEqAdd_3 : InlInrCondition_2 := by
  intro g
  refine ⟨fun τ y m => ?_, fun M M' hM' ⟨k, hk⟩ => ?_⟩
  · unfold polynomialMvPolynomial
    rw [← tsum_mul_left, ← (Equiv.addRight fun j => m (.inr j)).tsum_eq]
    refine tsum_congr fun n => ?_
    have e : (fun j => ((Equiv.addRight (fun j => m (.inr j)) n j : ℤ) : ℂ) + -((y (.inr j) + m (.inr j) : ℚ) : ℂ)) =
        fun j => (n j : ℂ) + -(y (.inr j) : ℂ) := by
      funext j; simp
    simp only []
    rw [e, ← addEqMul, ← mul_one (ex (_ + (_ - _))), ← mulEqPow (∑ j, n j * m (.inl j)), ← addEqMul]
    congr 1
    generalize (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) = q
    simp only [dotProduct, Finset.sum_div]
    push_cast
    rw [add_sub_assoc, add_sub_assoc, add_left_comm, add_assoc]
    congr 1
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · subst hk
    have mvPolynomialInProof : 0 < k := Nat.pos_of_mul_pos_left hM'
    let e : toLexInProof g M → toLexInProof g (M * k) := fun c i => ⟨c i * k, Nat.mul_lt_mul_of_pos_right (c i).2 mvPolynomialInProof⟩
    have he : ∀ τ : Pt g, spanBound (M * k) τ ∘ e = spanBound M τ := fun τ => by
      funext c
      simp only [Function.comp, spanBound, e]
      congr 1; funext i; push_cast
      exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 mvPolynomialInProof.ne')
    constructor
    · rintro _ ⟨d, P, hP, -, rfl⟩
      exact ⟨d, rename e P, hP.rename_isHomogeneous, fun _ => trivial, by simp only [eval_rename, he]⟩
    · refine Subgroup.closure_mono fun γ h τ hτ => ?_
      obtain ⟨s, hs, h⟩ := h τ hτ
      exact ⟨s, hs, by rw [← he, ← he, h]; rfl⟩

theorem aevalIdentity_33 {κ : Type} [Fintype κ] {k : ℕ} {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous k) (f : ℂ →+* ℂ)
    (s : ℂ) (z : κ → ℂ) : eval₂ f (fun i => s * z i) P = s ^ k * eval₂ f z P := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = k := by
    have := hP (mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]; ring

theorem addEqAevalIdentity_2 (t0 : InlInrCondition_2) (τ : Pt g) {M : ℕ} (hM : 0 < M) {w w' : idealMvPowerSeries_2 g → ℤ}
    (h : ∀ i, ((2 * M ^ 2 : ℕ) : ℤ) ∣ w' i - w i) : (polynomialMvPolynomial τ fun i => (w' i : ℚ) / M) = polynomialMvPolynomial τ fun i => (w i : ℚ) / M := by
  choose k hk using h
  have m0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have m1 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have e : (fun i => (w' i : ℚ) / M) = fun i => (w i : ℚ) / M + ((2 * M * k i : ℤ) : ℚ) := by
    funext i
    rw [eq_add_of_sub_eq' (hk i)]; push_cast; field_simp
  rw [e, (t0 g).1 τ (fun i => (w i : ℚ) / M) fun i => 2 * M * k i]
  convert one_mul _
  rw [← mulEqPow (∑ j, (w (.inl j) * k (.inr j) - w (.inr j) * k (.inl j) + 2 * M ^ 2 * k (.inl j) * k (.inr j)))]
  congr 1
  rw [Finset.sum_div]; push_cast
  exact Finset.sum_congr rfl fun j _ => by field_simp

theorem coeffEqConstantCoeff (t0 : InlInrCondition_2) (decayLog : InlInrCondition_3) (c0 : addSubgroupToAffine) : MvPolynomialAlgebraicNumbers := by
  have fwd : ∀ g σ (u : ℕ → matrixSymplecticGroup g ℤ) (M N : ℕ), 0 < N → 2 * M ^ 2 ∣ N → ∀ f ∈ univSubgroup M, ∃ f' ∈ univSubgroup M,
      ∀ x x', CoreConditionGeneralPosition σ u N x x' → (f x = 0 ↔ f' x' = 0) := by
    rintro g σ u M N hN d _ ⟨k, P, hP, -, rfl⟩
    have hM : 0 < M := Nat.pos_of_ne_zero fun h => by simp [h] at d; omega
    have red : ∀ w : idealMvPowerSeries_2 g → ℤ, ∃ (c : toLexInProof g M) (ζ : ℂ), ∀ τ : Pt g, (polynomialMvPolynomial τ fun i => (w i : ℚ) / M) = ζ * spanBound M τ c := by
      intro w
      have a : ∀ i, 0 ≤ w i % M := fun i => Int.emod_nonneg _ (by omega)
      have b : ∀ i, w i % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
      refine ⟨fun i => ⟨(w i % M).toNat, by have := a i; have := b i; omega⟩, _, fun τ =>
        Eq.trans ?_ ((t0 g).1 τ _ fun i => w i / M)⟩
      congr 1; funext i
      have m0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
      have e := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv (w i) M)
      rw [← Int.cast_natCast (w i % M).toNat, Int.toNat_of_nonneg (a i), ← e]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      field_simp
    choose π ζ hπ using fun c : toLexInProof g M => red (u N *ᵥ fun i => ((c i : ℕ) : ℤ))
    refine ⟨_, ⟨1 * k, eval₂ (C.comp (σ : ℂ →+* ℂ)) (fun c => C (ζ c) * X (π c)) P,
      hP.eval₂ _ _ (fun r => isHomogeneous_C _ _) fun c => isHomogeneous_C_mul_X _ _, fun _ => trivial, rfl⟩, ?_⟩
    rintro x x' ⟨v, mv, comapIffValuation⟩
    obtain ⟨κ, hκ, val⟩ := mv.val
    have e : (σ : ℂ →+* ℂ) ∘ spanBound M x = fun c => κ * (ζ c * spanBound M x' (π c)) := by
      funext c
      have := val M N hN d fun i => ((c i : ℕ) : ℤ)
      simp only [Int.cast_natCast] at this
      rw [← hπ, ← addEqAevalIdentity_2 t0 x' hM (w' := v N *ᵥ fun i => ((c i : ℕ) : ℤ)) fun i => ?_]
      · exact this
      · rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.dvd_sum fun j _ => (coreCondition d comapIffValuation i j).mul_right _
    have e1 : σ (eval (spanBound M x) P) = κ ^ k * eval₂ (σ : ℂ →+* ℂ) (fun c => ζ c * spanBound M x' (π c)) P := by
      rw [← aevalIdentity_33 hP, ← e]
      exact eval₂_comp_left (σ : ℂ →+* ℂ) (RingHom.id ℂ) (spanBound M x) P
    have e2 : eval (spanBound M x') (eval₂ (C.comp (σ : ℂ →+* ℂ)) (fun c => C (ζ c) * X (π c)) P) =
        eval₂ (σ : ℂ →+* ℂ) (fun c => ζ c * spanBound M x' (π c)) P := by
      rw [eval₂_comp_left]
      congr 1
      · ext r; simp
      · funext c; simp
    simp only []
    rw [e2, ← map_eq_zero_iff σ σ.injective, e1, mul_eq_zero, or_iff_right (pow_ne_zero k hκ)]
  intro g σ τ τ' u M N mk hN d
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  refine ⟨fun a b ⟨_, m, _⟩ => ⟨m.src, m.tgt⟩, decayLog g σ τ τ' u mk N hN, fun b hb => ?_, fwd g σ u M N hN d,
    fun f' hf' => ?_⟩
  · obtain ⟨a, h⟩ := decayLog g σ.symm τ' τ u' mk' N hN b hb
    exact ⟨a, ((hu' N hN).2.2 a b).2 h⟩
  · obtain ⟨f, hf, h⟩ := fwd g σ.symm u' M N hN d f' hf'
    exact ⟨f, hf, fun a b r => (h b a (((hu' N hN).2.2 a b).1 r)).symm⟩

end colIdentityMemValuationSubring
end SiegelModularVarieties
