import P.PadicFrobeniusMethod.FrobeniusEigenvalues.LagrangeMemOfMemErase
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.IsNilpotentMinpoly
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.Ext
import P.PureShimuraVarieties.GeneralPosition.DecSmulEqZeroOfRight
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.H
open Polynomial Finset Matrix Dt PureShimura.L

theorem rangeIdentity_2 : subgroupRingAut := fun _ h => IntermediateField.mem_bot.1 (SpecialPointFrobenius.sumCongrDotProductSmulEq ⊥ fun σ _ => h σ)
variable {n : ℕ} {L : LieLattice n} {S : Finset ℂ} {P : ℚ[X]}
theorem idealSpanEqAlgebraMap (K : Type) [Field K] [CharZero K] (x : MatrixMvPolynomialCondition n ℚ) : idealSpan_3 K (ad L ℚ x) = ad L K (algebraMap ℚ K ∘ x) := by
  ext; simp [ad, Matrix.sum_apply, Rat.smul_def]
theorem isIntegralInProof_24 (A : FlipCondition n ℤ) : IsIntegral ℤ (SubgroupZModCondition.isAlgebraicIff A) :=
  map_isIntegral_int (Int.castRingHom ℚ).mapMatrix (Algebra.IsIntegral.isIntegral A)
theorem totalDegreeIffEval {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ] {x r : K} (h : aeval (algebraMap K ℂ x) P = algebraMap K ℂ r) :
    aeval x P = r := (algebraMap K ℂ).injective ((aeval_algebraMap_apply ℂ x P).symm.trans h)
theorem aevalInProof_4 {t : MatrixMvPolynomialCondition n ℚ} (h : SubColIdentityCondition S (ad L ℚ t)) (m : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → aeval (a + b) P = aeval a P * aeval b P) :
    MvPolynomialIsHomogeneousCondition L (aeval (ad L ℚ t) P) := fun x => injectiveIdealSpan_2 (K := ℂ) (by
  have E := fun {v b} e => idealSpanEqAeval (K := ℂ) (A := ad L ℚ t) (v := v) (b := b) e P
  rw [map_mul, map_mul, idealSpanEqAlgebraMap ℂ x, idealSpanEqAlgebraMap ℂ (_ *ᵥ x), ← idealSpanEqAlgebraMap_2]
  generalize idealSpan_3 ℂ (aeval (ad L ℚ t) P) = g at E
  refine h.ext (f := LinearMap.mulLeft ℂ g ∘ₗ matrixInProof_14 L ℂ) (f' := LinearMap.mulRight ℂ g ∘ₗ matrixInProof_14 L ℂ ∘ₗ toLin' g) (fun a measureInProof_2 u euImpl => ?_) _
  refine Matrix.ext_of_mulVec_single fun i => h.ext (f := toLin' (g * ad L ℂ u)) (f' := toLin' (ad L ℂ (g *ᵥ u) * g))
    (fun b submoduleInProof_8 v ev => ?_) _
  have e : idealSpan_3 ℂ (ad L ℚ t) *ᵥ ad L ℂ u *ᵥ v = (a + b) • ad L ℂ u *ᵥ v := by
    rw [idealSpanEqAlgebraMap] at euImpl ev ⊢
    rw [arithmeticEqMvPolynomial, euImpl, ev, matrixMapSmulEq, smul_mulVec, mulVec_smul, add_smul]
  rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, E e, E euImpl, E ev, matrixMapSmulEq, smul_mulVec, mulVec_smul, smul_smul]
  by_cases z : ad L ℂ u *ᵥ v = 0
  · rw [z, smul_zero, smul_zero]
  · rw [m a measureInProof_2 b submoduleInProof_8 (h.zModIff e z)])
theorem minpolySeparable_4 {y : MatrixMvPolynomialCondition n ℝ} (h : y ∈ pts L) {t : MatrixMvPolynomialCondition n ℚ} (e : ad L ℝ y *ᵥ isAdicCompleteIdeal t = 0) : (minpoly ℚ (ad L ℚ t)).Separable := by
  refine minpolySeparable_2 (matrixPosDef h) ?_ (Commute.refl _).neg_right
  have c := mulIdentity_3 (L := L) y (isAdicCompleteIdeal t)
  rw [e, valueEqZero] at c
  rw [show idealSpan_3 ℝ (ad L ℚ t) = ad L ℝ (isAdicCompleteIdeal t) from idealSpanEqAlgebraMap ℝ t, matrixInProof_17, mul_neg, ← mul_assoc, mulIdentity_13, matrixInProof_21, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (isKillingDistinct L ℝ * (ad L ℝ y * c + c * ad L ℝ y))

theorem aevalIdentity_4 (auImpl : SpecialPointFrobenius.DetMatrixCondition_2) : IntermediateFieldPrimesCondition := fun D => by
  classical
  obtain ⟨c, hc⟩ := sMemEval rangeIdentity_2 (D.n + 1)
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => ∑ j, ∑ k, (D.L.c k i j).natAbs).bddAbove
  refine ⟨(C + 1 + 1) * (2 * (D.n + 1) * (D.n + 1) + c), fun y hy t B hB e => ?_⟩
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
    refine le_trans ?_ (Nat.cast_le.2 (Nat.mul_le_mul_right B (hC ⟨i, rfl⟩)))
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

theorem den (sp : SpecialPointFrobenius.PolynomialNatDegreeCondition) (auImpl : SpecialPointFrobenius.DetMatrixCondition_2) : IsAlgClosedMvPolynomialCondition_2 := fun D => ⟨2 * D.n * D.n, fun 𝔱 x δ₀ δ N N' valuationBound h₀ h ⟨inlInr_2, _, A, _, hA, _⟩ l => by
  have a : ∀ δ, DetTopCondition D 𝔱 δ → (minpoly ℚ δ).Separable ∧ ∀ b ∈ cardEqNatDegree δ, ‖b‖ = 1 := fun δ h =>
    have := auImpl D x valuationBound.1.1 δ h.1.1 h.2.1 ((submoduleIff (W := LinearMap.eqLocus (toLin' (matrixInProof_4 δ)) LinearMap.id)).2
      (fun a m => (matrixIdentity_8 δ a).trans (congrArg isAdicCompleteIdeal (h.2.2 a m))) valuationBound.1.2.2)
    ⟨this.2.1, fun b m => this.2.2.1 b (mem_rootSet.2 ⟨algebraicIndependentIff_2 _, aevalIff_27.1 m⟩)⟩
  have smImpl : ∀ {g : FlipCondition D.n ℚ} {v : MatrixMvPolynomialCondition D.n ℂ} {b : ℂ} (N : ℕ), idealSpan_3 ℂ g *ᵥ v = b • v → idealSpan_3 ℂ ((N : ℚ) • g) *ᵥ v = (N * b) • v :=
    fun N e => by rw [map_smul, smul_mulVec, e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨s, u⟩ := a _ h₀
  obtain ⟨l1, l2Impl⟩ := evalIdentity_9 s h₀.2.2 l
  refine ⟨s, fun a => ⟨l1 a, h₀.2.2 a⟩, fun submoduleMatrix i => ?_⟩
  obtain ⟨d, d0, dl, hd⟩ := (aevalEqZeroOfDvdAevalEqZeroMinpoly s).den rangeIdentity_2 mvPolynomialInProof_326 (R := N) cardLeN_2 inlInr_2 (fun i j => by
    have := congrArg (fun B : FlipCondition D.n ℚ => (B i j : ℂ)) hA
    simp only [SubgroupZModCondition.isAlgebraicIff, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    exact this ▸ isIntegralAlgebraMapIsIntegral _) fun b m => by
      obtain ⟨v, v0, e⟩ := idealSpanIdentity_3 m
      exact ⟨isIntegralCard (hA ▸ isIntegralInProof_24 A) (smImpl N e) v0, by rw [norm_mul, u b m, mul_one, Complex.norm_natCast]⟩
  obtain ⟨δ₁, -, pl, -⟩ := sp D 𝔱 x valuationBound
  have c : δ * δ₀ = δ₀ * δ := by
    obtain ⟨P, rfl⟩ := pl δ h
    obtain ⟨Q, rfl⟩ := pl δ₀ h₀
    rw [← map_mul, ← map_mul, mul_comm]
  have k : ∀ b ∈ cardEqNatDegree δ₀, ∃ a : ℂ, NilIsNilpotentEngelCases (N' * a) ∧ ‖a‖ = 1 ∧ ∀ v, idealSpan_3 ℂ δ₀ *ᵥ v = b • v → idealSpan_3 ℂ δ *ᵥ v = a • v := fun b m => by
    obtain ⟨r, hr⟩ := l2Impl δ c h.2.2 b m
    obtain ⟨v, v0, e⟩ := idealSpanIdentity_3 m
    exact ⟨r, isIntegralCard i (smImpl N' (hr v e)) v0, (a δ h).2 r ((aevalEqZeroOfDvdAevalEqZeroMinpoly (a δ h).1).zModIff (hr v e) v0), hr⟩
  choose Z hZImpl using hd ((N' : ℚ) • δ) fun b m => (k b m).elim fun r hr => ⟨_, hr.1, fun v e => smImpl N' (hr.2.2 v e)⟩
  choose Z' hZ' using hd ((N' : ℚ) • δ⁻¹) fun b m => (k b m).elim fun r hr => ⟨N' * r⁻¹, by
    rw [Complex.inv_eq_conj hr.2.1, ← map_natCast (starRingEnd ℂ), ← map_mul]
    exact map_isIntegral_int _ hr.1, fun v e => smImpl N' (by
      rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (hr.2.1.trans_ne one_ne_zero)), ← mulVec_smul, ← hr.2.2 v e, mulVec_mulVec, ← map_mul,
        nonsing_inv_mul _ h.2.1.isUnit, map_one, one_mulVec])⟩
  refine ⟨d, dl, mul_pos d0 submoduleMatrix, h.2.1, of Z, of Z', Matrix.ext fun i j => (hZImpl i j).trans ?_, Matrix.ext fun i j => (hZ' i j).trans ?_⟩ <;>
  simp [mul_assoc]⟩

end PureShimura.PadicFrobenius.H
