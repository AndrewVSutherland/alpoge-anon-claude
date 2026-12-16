import P.PadicFrobeniusMethod.FrobeniusEigenvalues.DetNeZeroOfLeftInverseToLin
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubSmulEqNegOfAddEqZeroRight

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses
open PureShimura PureShimura.PadicFrobenius PureShimura.PadicFrobenius.H Polynomial Finset

def cardInProof_2 (k : ℕ) : ℕ := (2 * EvalMatrixSingleCondition.K k + 1) ^ k * (EvalMatrixSingleCondition.K k * EvalMatrixSingleCondition.K k)
def subalgebraMatrixOfReal (k : ℕ) : ℕ := (3 * (k * k * (k * (cardInProof_2 k + cardInProof_2 k))) + 1 + 1) * cardInProof_2 k * k
def gam_2 (n C : ℕ) : ℕ := (C + 1 + 1) * (2 * (n + 1) * (n + 1) + subalgebraMatrixOfReal (n + 1))
theorem eeInProof (k : ℕ) : ∀ S : Finset ℂ, S.card ≤ k → mvPolynomialInProof_2 S → 0 ∈ S → ∃ e : ℂ → ℂ → ℤ, (∀ a b, |e a b| ≤ cardInProof_2 k) ∧
    (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → ∀ c, e (a + b) c = e a c + e b c) ∧ (∀ (σ : ℂ ≃+* ℂ) a b, e (σ a) (σ b) = e a b) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ c ∈ S, c ≠ 0 ∧ e a c ≠ e b c := by
  classical
  have hK := EvalMatrixSingleCondition.existsCard_4 k
  rw [cardInProof_2]
  generalize EvalMatrixSingleCondition.K k = K at hK ⊢
  intro S c st z
  let V := (Fintype.piFinset fun _ : S => Icc (-K : ℤ) K).filter (AdImpl Subtype.val)
  have rangeIff_2 : ∀ v, v ∈ V ↔ (∀ a, |v a| ≤ K) ∧ AdImpl Subtype.val v := fun v => by
    simp only [V, mem_filter, Fintype.mem_piFinset, mem_Icc, abs_le]
  let u : (S → ℤ) → ℂ → ℤ := fun v a => if h : a ∈ S then v ⟨a, h⟩ else 0
  have hu : ∀ v a (h : a ∈ S), u v a = v ⟨a, h⟩ := fun v a h => dite_eq_left h
  have ub : ∀ v ∈ V, ∀ a, |u v a| ≤ K := fun v m a => by
    by_cases h : a ∈ S
    · rw [hu v a h]; exact ((rangeIff_2 v).1 m).1 _
    · simp [u, h]
  refine ⟨fun a b => ∑ v ∈ V, u v a * u v b, fun a b => ?_, fun a measureInProof_2 b submoduleInProof_8 m c => ?_, fun σ a b => ?_, fun a measureInProof_2 b submoduleInProof_8 ne => ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((K : ℤ) * K) fun v m => ?_).trans ?_)
    · rw [abs_mul]; exact mul_le_mul (ub v m a) (ub v m b) (abs_nonneg _) K.cast_nonneg
    · have : V.card ≤ (2 * K + 1) ^ k := (card_filter_le _ _).trans (by
        rw [Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_coe]
        exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c))
      rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul K]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.2 this) (mul_self_nonneg _)
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun v mv => by rw [← add_mul, hu v a measureInProof_2, hu v b submoduleInProof_8, hu v _ m, ((rangeIff_2 v).1 mv).2 _ _ ⟨_, m⟩ rfl]
  · let g : S ≃ S := σ.toEquiv.subtypeEquiv (st σ)
    have e : ∀ v a, u v (σ a) = u (v ∘ g) a := fun v a => by
      by_cases h : a ∈ S
      · rw [hu _ _ h, hu _ _ ((st σ a).1 h)]; rfl
      · simp only [u, dite_eq_right h, dite_eq_right (mt (st σ a).2 h)]
    refine sum_bijective (· ∘ g) g.bijective.comp_right (fun v => ?_) fun v _ => by rw [e, e]
    rw [rangeIff_2, rangeIff_2, g.surjective.forall, AdImpl, g.surjective.forall₃]
    exact and_congr_right fun _ => forall₃_congr fun a b c => imp_congr_left
      (show σ a + σ b = σ c ↔ _ by rw [← map_add, σ.injective.eq_iff])
  · by_contra! h
    have h0 : ∀ c ∈ S, ∑ v ∈ V, u v a * u v c = ∑ v ∈ V, u v b * u v c := fun c m => by
      by_cases c0 : c = 0
      · refine sum_congr rfl fun v mv => ?_
        have := ((rangeIff_2 v).1 mv).2 ⟨c, m⟩ ⟨c, m⟩ ⟨c, m⟩ (by simp [c0])
        rw [hu v c m, show v ⟨c, m⟩ = 0 by omega, mul_zero, mul_zero]
      · exact h c m c0
    obtain ⟨v, h1, h2, h3⟩ := hK S (by simpa using c) Subtype.val ⟨a, measureInProof_2⟩ ⟨b, submoduleInProof_8⟩ ne
    have : ∑ v ∈ V, (u v a - u v b) * (u v a - u v b) = 0 := by
      simp only [mul_sub, sub_mul, sum_sub_distrib, h0 a measureInProof_2, h0 b submoduleInProof_8, sub_self]
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 this v ((rangeIff_2 v).2 ⟨h1, h2⟩)
    rw [mul_self_eq_zero, sub_eq_zero, hu _ _ measureInProof_2, hu _ _ submoduleInProof_8] at this
    exact h3 this
theorem sMemEval (fx : subgroupRingAut) (k : ℕ) : ∀ (S : Finset ℂ) (R : ℕ), S.card ≤ k → mvPolynomialInProof_2 S → 0 ∈ S → (∀ b ∈ S, NilIsNilpotentEngelCases b ∧ ‖b‖ ≤ R) →
    ∃ (F : ℂ → ℂ) (W : ℕ), 0 < W ∧ W ≤ (R + 2) ^ subalgebraMatrixOfReal k ∧ (∀ (σ : ℂ ≃+* ℂ) b, σ (F b) = F (σ b)) ∧
      (∀ b, F b ≠ 0 ∧ NilIsNilpotentEngelCases (W * F b) ∧ NilIsNilpotentEngelCases (W * (F b)⁻¹)) ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → F (a + b) = F a * F b) ∧
      ∀ m, 0 < m → Set.InjOn (F · ^ m) S := by
  classical
  have hE := eeInProof k
  rw [subalgebraMatrixOfReal]
  generalize cardInProof_2 k = E at hE ⊢
  intro S R c st z hS
  generalize hM : k * k * (k * (E + E)) = M
  obtain ⟨e, e1, e2, e3Impl, e4⟩ := hE S c st z
  let Q : ℂ[X] := ∏ x ∈ S.offDiag, (up S (e x.1 - e x.2) - up S (e x.2 - e x.1))
  have dg : ∀ a b, (up S (e a - e b)).natDegree ≤ k * (E + E) := fun a b => (natDegreeLeCard_5 (E := E + E) fun c => by
    have := abs_le.1 (e1 a c); have := abs_le.1 (e1 b c); simp only [Pi.sub_apply]; omega).trans (Nat.mul_le_mul_right _ c)
  have LatticeSubmoduleCondition : Q ≠ 0 := prod_ne_zero_iff.2 fun x m => sub_ne_zero.2 (by
    obtain ⟨c, m, c0, ne⟩ := e4 _ (mem_offDiag.1 m).1 _ (mem_offDiag.1 m).2.1 (mem_offDiag.1 m).2.2
    rcases ne.lt_or_gt with l | l
    · exact (evalEvalProdNe m c0 (sub_pos.2 l) (sub_nonpos.2 l.le)).symm
    · exact evalEvalProdNe m c0 (sub_pos.2 l) (sub_nonpos.2 l.le))
  have mvPowerSeries_6 : Q.natDegree ≤ M := (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ =>
    (natDegree_sub_le _ _).trans (max_le (dg _ _) (dg _ _))).trans (hM ▸ Nat.mul_le_mul_right _
      (by rw [offDiag_card]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul c c))))
  obtain ⟨s, sl, hs⟩ : ∃ s ≤ M, Q.eval ↑(3 * s) ≠ 0 := by
    by_contra! h
    refine LatticeSubmoduleCondition (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q ((range (M + 1)).image fun s => (3 * s : ℕ))
      (forall_mem_image.2 fun s m => h s (Nat.lt_succ_iff.1 (mem_range.1 m))) ?_)
    rw [card_image_of_injective _ fun a b h => by simpa using h, card_range]; omega
  let u : ℂ → ℂ := fun c => 1 + c * (3 * s : ℕ)
  have wittVector : ∀ c ∈ S, u c ∈ submonoidInProof_8 := fun c m => by
    have := (hS c m).1.mul (isIntegralInProof_10 s)
    change NilIsNilpotentEngelCases _; convert this using 1; simp only [u]; push_cast; ring
  have u0 := fun c m => zNeZero_3 (wittVector c m)
  have us : ∀ (σ : ℂ ≃+* ℂ) c, σ (u c) = u (σ c) := fun σ c => by simp only [u, map_add, map_one, map_mul, map_natCast]
  have ev : ∀ d, (up S d).eval ↑(3 * s) = ∏ c ∈ S, u c ^ (d c).toNat := fun d => by
    simp only [u, up, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
  have p3Impl : ∀ d : ℂ → ℕ, ∏ c ∈ S, u c ^ d c ∈ submonoidInProof_8 := fun d => prod_mem fun c m => pow_mem (wittVector c m) _
  obtain ⟨W, submoduleInProof_24, hW, subtypeRange⟩ := existsNatAbsNatAbsPos fx (fun σ => st.inlMemInr σ fun b _ => by rw [map_pow, us]) (isIntegralIsIntegralOne (p3Impl fun _ => E)) (zNeZero_3 (p3Impl _))
  have it : ∀ d : ℂ → ℤ, (∀ c, |d c| ≤ E) → NilIsNilpotentEngelCases (W * ∏ c ∈ S, u c ^ d c) := fun d h => subtypeRange _ (by
    convert isIntegralIsIntegralOne (p3Impl fun c => (E + d c).toNat) using 1
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun c m => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (u0 c m), Int.toNat_of_nonneg (by have := abs_le.1 (h c); omega)])
  have subfieldInProof_4 : ∀ a, ∏ c ∈ S, u c ^ e a c ≠ 0 := fun a => prod_ne_zero_iff.2 fun c m => zpow_ne_zero _ (u0 c m)
  refine ⟨fun a => ∏ c ∈ S, u c ^ e a c, W, submoduleInProof_24, ?_, fun σ b => st.inlMemInr σ fun c _ => by rw [map_zpow₀, us, e3Impl],
    fun b => ⟨subfieldInProof_4 b, it _ (e1 b), ?_⟩, fun a measureInProof_2 b submoduleInProof_8 m => ?_, fun m m0 a measureInProof_2 b submoduleInProof_8 h => by_contra fun ne => ?_⟩
  · have b : 1 + R * (3 * s) ≤ (R + 2) ^ (3 * M + 1 + 1) := by
      rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (bLePow_2 _ R))
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ c))
    rw [← Nat.cast_le (α := ℝ), hW, norm_prod, pow_mul, ← prod_const, Nat.cast_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c m => ?_
    rw [norm_pow, pow_mul, Nat.cast_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (le_trans ?_ (Nat.cast_le.2 b))) _
    rw [norm_one, norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_mul R]
    gcongr; exact (hS c m).2
  · simpa only [zpow_neg, prod_inv_distrib] using it (fun c => -e b c) fun c => (abs_neg _).trans_le (e1 b c)
  · rw [← prod_mul_distrib]
    exact prod_congr rfl fun c matrixInProof_8 => by rw [e2 a measureInProof_2 b submoduleInProof_8 m, zpow_add₀ (u0 c matrixInProof_8)]
  · refine hs ((eval_prod _ _ _).trans (prod_eq_zero (i := (a, b)) (mem_offDiag.2 ⟨measureInProof_2, submoduleInProof_8, ne⟩) ?_))
    rw [eval_sub, ev, ev, sub_eq_zero]
    refine aEqB_56 fx (p3Impl _) (p3Impl _) m0 ((div_pow _ _ _).trans ((div_eq_one_iff_eq (pow_ne_zero _ (subfieldInProof_4 b))).2 h)) ?_
    rw [← prod_div_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun c matrixInProof_8 => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (u0 c matrixInProof_8), ← zpow_add₀ (u0 c matrixInProof_8)]
    congr 1; simp only [Pi.sub_apply]; omega
open Matrix Dt PureShimura.L
theorem aevalIdentity_4 (auImpl : SpecialPointFrobenius.DetMatrixCondition_2) (D : Dt) {C : ℕ} (hC : ∀ i, ∑ j, ∑ k, (D.L.c k i j).natAbs ≤ C) : ∀ y ∈ D.X, ∀ (t : MatrixMvPolynomialCondition D.n ℤ) (B : ℕ),
    (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0 → ∃ θ, ∃ N ≤ (B + 2) ^ gam_2 D.n C, PadicFrobenius.intermediateFieldInProof D t θ N := by
  classical
  have hc := sMemEval rangeIdentity_2 (D.n + 1)
  rw [gam_2]
  generalize subalgebraMatrixOfReal (D.n + 1) = c at hc ⊢
  intro y hy t B hB e
  have eT : ad D.L ℚ (zeroLocusGt t) = SubgroupZModCondition.isAlgebraicIff (ad D.L ℤ t) := by
    ext; simp only [ad, SubgroupZModCondition.isAlgebraicIff, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply]; simp [zeroLocusGt]
  have eyImpl : idealSpan_3 ℝ (ad D.L ℚ (zeroLocusGt t)) *ᵥ y = (0 : ℝ) • y := by
    rw [show idealSpan_3 ℝ (ad D.L ℚ (zeroLocusGt t)) = ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt t)) from idealSpanEqAlgebraMap ℝ _, mulVecDotProductEq, e, neg_zero, zero_smul]
  have h := (aevalEqZeroOfDvdAevalEqZeroMinpoly (minpolySeparable_4 (connectedComponentIn_subset _ _ hy) e)).mono (subset_insert 0 _)
  have st : mvPolynomialInProof_2 (insert 0 (cardEqNatDegree (ad D.L ℚ (zeroLocusGt t)))) := fun σ b => by rw [mem_insert, mem_insert, mvPolynomialInProof_326 σ b, map_eq_zero]
  have cd := (card_insert_le 0 _).trans (Nat.succ_le_succ (cardLeN_2 (A := ad D.L ℚ (zeroLocusGt t))))
  have z := mem_insert_self 0 (cardEqNatDegree (ad D.L ℚ (zeroLocusGt t)))
  have hS : ∀ b ∈ insert 0 (cardEqNatDegree (ad D.L ℚ (zeroLocusGt t))), NilIsNilpotentEngelCases b ∧ ‖b‖ ≤ (C * B : ℕ) := fun b m => by
    rcases mem_insert.1 m with rfl | m
    · exact ⟨isIntegral_zero, norm_zero.trans_le (Nat.cast_nonneg _)⟩
    obtain ⟨v, v0, ev⟩ := idealSpanIdentity_3 m
    refine ⟨isIntegralCard (eT ▸ isIntegralInProof_24 _) ev v0, tBound (fun i => ?_) (Nat.cast_nonneg _) ev v0⟩
    refine le_trans ?_ (Nat.cast_le.2 (Nat.mul_le_mul_right B (hC i)))
    rw [sum_mul, Nat.cast_sum, idealSpanEqAlgebraMap]
    refine sum_le_sum fun j _ => ?_
    rw [sum_mul, Nat.cast_sum, ad, Matrix.sum_apply]
    refine norm_sum_le_of_le _ fun k _ => ?_
    have : |(t k : ℝ)| ≤ B := by exact_mod_cast hB k
    simpa [zeroLocusGt, Nat.cast_natAbs, mul_comm] using mul_le_mul_of_nonneg_left this (abs_nonneg (D.L.c k i j : ℝ))
  generalize insert 0 (cardEqNatDegree (ad D.L ℚ (zeroLocusGt t))) = S at h st cd z hS
  obtain ⟨F, W, submoduleInProof_24, tailIdentity_2, hcoordEach, NumberFieldLamCondition, hscalarImpl, FrameCondition_2⟩ := hc S _ cd st z hS
  obtain ⟨d, d0, dl, hd⟩ := h.den rangeIdentity_2 st (R := C * B) cd one_pos (fun i j => by simpa [eT, SubgroupZModCondition.isAlgebraicIff] using isIntegralAlgebraMapIsIntegral _) (by simpa using hS)
  have subfieldInProof_4 : F 0 = 1 := mul_left_cancel₀ (NumberFieldLamCondition 0).1 (by rw [← hscalarImpl 0 z 0 z (by rwa [add_zero]), add_zero, mul_one])
  obtain ⟨P, hP⟩ := univGtPow rangeIdentity_2 st (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => hcoordEach σ b
  obtain ⟨Q, hQ⟩ := univGtPow rangeIdentity_2 st (F := fun b => (F b)⁻¹) (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => by rw [map_inv₀, hcoordEach]
  simp only [id] at hP hQ
  have i1Impl : aeval (ad D.L ℚ (zeroLocusGt t)) Q * aeval (ad D.L ℚ (zeroLocusGt t)) P = 1 := (map_mul _ _ _).symm.trans
    ((h.eq fun b m => by rw [map_mul, map_one, hP b m, hQ b m, inv_mul_cancel₀ (NumberFieldLamCondition b).1]).trans (map_one _))
  have i2Impl := mul_eq_one_comm.1 i1Impl
  have hm := aevalInProof_4 h fun a measureInProof_2 b submoduleInProof_8 m => by rw [hP a measureInProof_2, hP b submoduleInProof_8, hP _ m, hscalarImpl a measureInProof_2 b submoduleInProof_8 m]
  have xEqZero : ∀ P : ℚ[X], aeval (0 : ℂ) P = 1 → matrixInProof_4 (aeval (ad D.L ℚ (zeroLocusGt t)) P) *ᵥ y = y := fun P h =>
    (idealSpanEqAeval eyImpl P).trans (by rw [totalDegreeIffEval (r := 1) (by rwa [map_zero, map_one]), one_smul])
  have ddImpl : ∀ P : ℚ[X], (∀ b ∈ S, NilIsNilpotentEngelCases (W * aeval b P)) → ∀ i j, ((d * W : ℕ) * aeval (ad D.L ℚ (zeroLocusGt t)) P i j).den = 1 := fun P h i j => by
    obtain ⟨z, hz⟩ := hd ((W : ℚ) • aeval (ad D.L ℚ (zeroLocusGt t)) P) (fun b m => ⟨_, h b m, fun v e => by
      rw [map_smul, smul_mulVec, idealSpanEqAeval e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]⟩) i j
    rw [Nat.cast_mul, mul_assoc, ← show (z : ℚ) = d * (W * _) from hz, Rat.den_intCast]
  refine ⟨_, d * W, ?_, ⟨mul_pos d0 submoduleInProof_24, (auImpl D y hy _ hm (det_ne_zero_of_left_inverse i1Impl) (xEqZero P ((hP 0 z).trans subfieldInProof_4))).1.2.2, _,
    (auImpl D y hy _ (hm.fderivIdentity i2Impl) (det_ne_zero_of_left_inverse i2Impl) (xEqZero Q (by rw [hQ 0 z, subfieldInProof_4, inv_one]))).1.2.2, i1Impl, i2Impl, fun i j =>
    ⟨ddImpl P (fun b m => hP b m ▸ (NumberFieldLamCondition b).2.1) i j, ddImpl Q (fun b m => hQ b m ▸ (NumberFieldLamCondition b).2.2) j i⟩⟩, aeval_mem_adjoin_singleton ℚ _,
    fun m m0 => ?_⟩
  · rw [pow_mul]
    refine ((Nat.mul_le_mul dl tailIdentity_2).trans_eq (pow_add _ _ _).symm).trans (Nat.pow_le_pow_left ?_ _)
    rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (bLePow_2 _ B))
  obtain ⟨G, hG⟩ := univGtPow rangeIdentity_2 st (F := id) (FrameCondition_2 m m0) (fun σ b _ => by rw [map_pow, hcoordEach]) fun _ _ _ => rfl
  have hDLeG : aeval (aeval (ad D.L ℚ (zeroLocusGt t)) P ^ m) G = ad D.L ℚ (zeroLocusGt t) := by
    rw [← map_pow, aeval_algHom_apply]
    exact (h.eq fun b submoduleInProof_8 => by rw [← aeval_algHom_apply, map_pow, hP b submoduleInProof_8, aeval_X]; exact hG b submoduleInProof_8).trans (aeval_X _)
  refine ⟨Set.mem_of_eq_of_mem hDLeG.symm (aeval_mem_adjoin_singleton ℚ _), fun a => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [← hDLeG, aevalIdentity_77 (e.trans (one_smul ℚ a).symm), totalDegreeIffEval (r := 0) (by simpa [subfieldInProof_4] using hG 0 z), zero_smul]
  · rw [← map_pow, aevalIdentity_77 (e.trans (zero_smul ℚ a).symm), totalDegreeIffEval (r := 1) (by simp [hP 0 z, subfieldInProof_4]), one_smul]

end PureShimuraBounds.EffectiveWitnesses
