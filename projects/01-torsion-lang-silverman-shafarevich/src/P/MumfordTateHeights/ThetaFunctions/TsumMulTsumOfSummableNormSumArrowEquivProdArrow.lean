import P.MumfordTateHeights.SymplecticBlockEmbeddings.LieToR
import P.SiegelModularVarieties.LieNormalizers.Term

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MumfordTateBounds
open Matrix Complex SiegelModularVarieties.ThetaGaloisAction
variable {g : ℕ}

theorem intermediateFieldIdentity_9 (τ : Pt g) (y : idealMvPowerSeries_2 g → ℝ) : intermediateFieldInProof_9 τ y = intermediateFieldInProof_2 τ (fderivEqZero y) := by
  unfold intermediateFieldInProof_9 intermediateFieldInProof_2 term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, matrixMatrixEq, fderivEqZero, sub_eq_add_neg, neg_div]

theorem subringIdentityIdentity_247 (x y : idealMvPowerSeries_2 g → ℝ) : (ThetaFunctions.subringIdentity (-J (Fin g) ℤ) x y : ℂ) = -subringIdentity (J (Fin g) ℤ) (fderivEqZero x) (fderivEqZero y) := by
  simp [ThetaFunctions.subringIdentity, subringIdentity, dotProduct, mulVec, matrixIdentity_70, fderivEqZero, -Fintype.sum_sum_type]

theorem addIdentity_951 (x y : idealMvPowerSeries_2 g → ℝ) : fderivEqZero (x + y) = fderivEqZero x + fderivEqZero y := funext fun _ => ofReal_add _ _

theorem trdegIdentity (τ : Pt g) (q p : idealMvPowerSeries_2 g → ℝ) : ThetaFunctions.subringInProof_7 (-J (Fin g) ℤ) q (intermediateFieldInProof_9 τ) p =
    ex (-subringIdentity (J (Fin g) ℤ) (fderivEqZero q) (fderivEqZero p) / 2) * intermediateFieldInProof_2 τ (fderivEqZero p + fderivEqZero q) := by
  rw [ThetaFunctions.subringInProof_7, intermediateFieldIdentity_9, addIdentity_951, ← subringIdentityIdentity_247, ThetaFunctions.eeImpl, ex, ofReal_div, ofReal_ofNat]

theorem inrLeCard (l1 : coefficientNormImpl) : oneBound_21 := by
  refine fun g τ h => ⟨?_, fun q w => ?_⟩
  · rw [funext (intermediateFieldIdentity_9 τ)]
    exact (intermediateFieldInProof_46 h).1.comp (by unfold fderivEqZero; fun_prop)
  have sq : ∀ v, matrixInProof_12 (ofRealIdentity τ) *ᵥ matrixInProof_12 (ofRealIdentity τ) *ᵥ v = -v := fun v => by
    rw [mulVec_mulVec, ← map_mul, ((l1 g).1 τ h).1, map_neg, map_one, neg_mulVec, one_mulVec]
  have e1 : (ThetaFunctions.detIdentity (-J (Fin g) ℤ) (-ofRealIdentity τ) w : ℂ) = subringIdentity (J (Fin g) ℤ) (matrixInProof_12 (ofRealIdentity τ) *ᵥ fderivEqZero w) (fderivEqZero w) := by
    rw [ThetaFunctions.detIdentity, subringIdentityIdentity_247, ← matrixIdentity_257, map_neg, neg_mulVec, ← neg_one_smul ℂ, ← neg_one_smul ℂ (_ *ᵥ _), subringIdentityIdentity]
    simp
  have e2 : ∀ t : ℂ, fderivEqZero (ThetaFunctions.integralBound (-ofRealIdentity τ) t w) = t • ((1 / 2 : ℂ) • fderivEqZero w + (I / 2) • matrixInProof_12 (ofRealIdentity τ) *ᵥ fderivEqZero w) +
      (starRingEnd ℂ t) • ((1 / 2 : ℂ) • fderivEqZero w + (-I / 2) • matrixInProof_12 (ofRealIdentity τ) *ᵥ fderivEqZero w) := fun t => by
    rw [matrixIdentity_257, ThetaFunctions.integralBound, neg_mulVec]
    ext i
    apply Complex.ext <;> simp [fderivEqZero] <;> ring
  have e3Impl : ∀ s : ℂ, ThetaGaloisAction.submoduleMatrix_2 (J (Fin g) ℤ) (intermediateFieldInProof_2 τ) (s • ((1 / 2 : ℂ) • fderivEqZero w + (-I / 2) • matrixInProof_12 (ofRealIdentity τ) *ᵥ fderivEqZero w)) := by
    intro s
    obtain ⟨v, hvImpl⟩ := (matrixIffElim l1 h (s • ((1 / 2 : ℂ) • fderivEqZero w + (-I / 2) • matrixInProof_12 (ofRealIdentity τ) *ᵥ fderivEqZero w))).1 (by
      simp only [mulVec_smul, mulVec_add, sq]
      match_scalars
      · linear_combination s / 2 * I_mul_I
      · ring)
    exact hvImpl ▸ submoduleMatrixIntermediateField h.1 v
  generalize matrixInProof_12 (ofRealIdentity τ) *ᵥ fderivEqZero w = v at e1 e2 e3Impl
  convert (show Differentiable ℂ fun t : ℂ => ex (t * (-subringIdentity (J (Fin g) ℤ) (fderivEqZero q) ((1 / 2 : ℂ) • fderivEqZero w + (I / 2) • v) / 2))
    by fun_prop).mul ((intermediateFieldInProof_46 h).2 (fderivEqZero q) ((1 / 2 : ℂ) • fderivEqZero w + (I / 2) • v)) using 2
  rename_i t
  rw [trdegIdentity, e2, add_comm _ (fderivEqZero q), ← add_assoc, e3Impl, ← mul_assoc, mul_right_comm, Pi.mul_apply, ex, ex, ex, ← exp_add,
    ← exp_add]
  congr 2
  push_cast
  simp only [subringIdentityIdentity_7, subringIdentityIdentity_5, subringIdentityIdentity, subringIdentityIdentity_2, e1, ← mul_conj']
  have a := jTransposeJSquared.specIdentity_2 v v
  have b := jTransposeJSquared.specIdentity_2 (fderivEqZero w) (fderivEqZero w)
  have c := jTransposeJSquared.specIdentity_2 v (fderivEqZero w)
  linear_combination -(Real.pi * t * starRingEnd ℂ t) * (I / 8 * b - I ^ 3 / 8 * a + I ^ 2 / 4 * c -
    subringIdentity (J (Fin g) ℤ) v (fderivEqZero w) / 2 * I_mul_I) - Real.pi * I * starRingEnd ℂ t / 2 *
    (jTransposeJSquared.specIdentity_2 (fderivEqZero q) (fderivEqZero w) - I * jTransposeJSquared.specIdentity_2 (fderivEqZero q) v)

theorem expPiMulIEq (n : ℤ) : ex (n / 2) = 1 ∨ ex (n / 2) = -1 :=
  mul_self_eq_one_iff.1 (by rw [← addEqMul, add_halves, mulEqPow])

theorem jSquaredOneApply (l1 : coefficientNormImpl) (base : SubringBaseCondition) (d1 : oneBound_21) : StdIntermediateFieldCondition := by
  refine fun g => ⟨⟨by simp [J_squared], ?_⟩, fun τ h => ?_⟩
  · rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have val : ∀ y : idealMvPowerSeries_2 g → ℚ, intermediateFieldInProof_9 τ (fun i => (y i : ℝ)) = polynomialMvPolynomial τ y := fun y => by simp [intermediateFieldInProof_9, polynomialMvPolynomial]
  obtain ⟨sq, sp, p, -⟩ := (l1 g).1 τ h
  have e : ∀ x y, ThetaFunctions.subringIdentity (-J (Fin g) ℤ) ((-ofRealIdentity τ) *ᵥ x) y = x ⬝ᵥ matrixInProof_17 τ *ᵥ y := fun x y => by
    rw [matrixInProof_17, ← eq_neg_of_add_eq_zero_left sp, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, ThetaFunctions.subringIdentity,
      show (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = matrixInProof_6 (-J (Fin g) ℤ) from rfl, map_neg, matrixIdentity_122, neg_mulVec, neg_mulVec,
      neg_dotProduct_neg]
  refine ⟨⟨⟨by simp, isUnit_det_of_left_inverse (B := J _ ℤ) (by simp [J_squared]), by simpa using sq, fun x y => ?_,
    fun x hx => (p.dotProduct_mulVec_pos hx).trans_eq (e x x).symm⟩, d1 g τ h, fun a => ?_, fun x => ?_, fun h0 => ?_⟩, val⟩
  · rw [e, e, dotProduct_mulVec, ← mulVec_transpose, show (matrixInProof_17 τ)ᵀ = matrixInProof_17 τ from p.1, dotProduct_comm]
  · have : ThetaFunctions.subringInProof_7 (-J (Fin g) ℤ) (ThetaFunctions.toSubmoduleInProof a) (intermediateFieldInProof_9 τ) = aevalIdentity_3 a • intermediateFieldInProof_9 τ := funext fun p => by
      rw [trdegIdentity, show fderivEqZero (ThetaFunctions.toSubmoduleInProof a) = zeroLocusGt a from funext fun i => ofReal_intCast _, intermediateFieldEqAevalIdentity, ← mul_assoc,
        mul_left_comm, ← addEqMul, neg_div, neg_add_cancel, oneIdentity, mul_one, Pi.smul_apply, intermediateFieldIdentity_9, smul_eq_mul]
    rw [this, aevalIdentity_3, dotProductIsSymmEq]
    exact (expPiMulIEq _).imp (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · rw [intermediateFieldIdentity_9, intermediateFieldIdentity_9, intermediateFieldInProof_2, intermediateFieldInProof_2, ← (Equiv.neg _).tsum_eq, show fderivEqZero (-x) = -fderivEqZero x from funext fun _ => ofReal_neg _]
    congr 1; ext n
    simp only [term, Equiv.neg_apply, map_neg, Pi.neg_comp, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
  · obtain ⟨M, M0, b⟩ := base g 1 one_pos
    obtain ⟨-, 𝒯, B⟩ := b M M0 dvd_rfl
    obtain ⟨T, hT, powerSeries⟩ := B.aevalIdentity_3 τ h
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
    exact Finset.prod_ne_zero_iff.1 powerSeries c hc ((val _).symm.trans (congrFun h0 _))

def matrixGtEval (τ : Pt g) (y : idealMvPowerSeries_2 g → ℂ) (m : Fin g → ℂ) : ℂ :=
  ex ((m - y ∘ .inr) ⬝ᵥ τ *ᵥ (m - y ∘ .inr) / 2 + (m - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)

theorem subringIdentityEqMul_6 (τ : Pt g) (y : idealMvPowerSeries_2 g → ℂ) (a b : Fin g → ℂ) (k : Fin g → ℤ) :
    ex (-subringIdentity (J (Fin g) ℤ) (Sum.elim b a) y / 2) * term τ (y + Sum.elim b a) k =
      ex (b ⬝ᵥ zeroLocusGt k - b ⬝ᵥ a / 2) * matrixGtEval τ y (zeroLocusGt k - a) := by
  have e1 : (y + Sum.elim b a) ∘ .inl = y ∘ .inl + b := rfl
  have e2 : (y + Sum.elim b a) ∘ .inr = a + y ∘ .inr := add_comm (y ∘ .inr) a
  simp only [term, matrixGtEval, ← addEqMul, e1, e2, subringIdentityEqInl, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  congr 1
  generalize _ ⬝ᵥ τ *ᵥ _ = s
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm b]
  ring

theorem addEqMul_61 (τ : Pt g) (x y z w : idealMvPowerSeries_2 g → ℂ) (a b c d : Fin g → ℂ) :
    matrixGtEval τ ((1 / 2 : ℂ) • (x + y + z + w)) ((1 / 2 : ℂ) • (a + b + c + d)) *
      matrixGtEval τ ((1 / 2 : ℂ) • (x + y - z - w)) ((1 / 2 : ℂ) • (a + b - c - d)) *
      (matrixGtEval τ ((1 / 2 : ℂ) • (x - y + z - w)) ((1 / 2 : ℂ) • (a - b + c - d)) *
      matrixGtEval τ ((1 / 2 : ℂ) • (x - y - z + w)) ((1 / 2 : ℂ) • (a - b - c + d))) =
    matrixGtEval τ x a * matrixGtEval τ y b * (matrixGtEval τ z c * matrixGtEval τ w d) := by
  simp only [matrixGtEval, ← addEqMul]
  congr 1
  simp only [dotProduct, mulVec_sub, mulVec_add, mulVec_smul, Pi.smul_comp, Pi.add_comp, Pi.sub_comp, Finset.sum_div,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem hasSumGtSum_2 {κ : Type} {a b c d : κ → ℂ} (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖)
    (hc : Summable fun n => ‖c n‖) (hd : Summable fun n => ‖d n‖) :
    HasSum (fun n : (κ × κ) × κ × κ => a n.1.1 * b n.1.2 * (c n.2.1 * d n.2.2))
      ((∑' n, a n) * (∑' n, b n) * (∑' n, c n) * ∑' n, d n) := by
  have h1 := ha.mul_norm hb
  have h2 := hc.mul_norm hd
  rw [mul_assoc, tsum_mul_tsum_of_summable_norm ha hb, tsum_mul_tsum_of_summable_norm hc hd,
    tsum_mul_tsum_of_summable_norm h1 h2]
  exact (summable_mul_of_summable_norm h1 h2).hasSum

def elimInProof_5 (c : Fin g → Fin 2) : Fin g → ℤ := fun i => (c i : ℕ)

abbrev hb (c : Fin g → Fin 2) : Fin g → ℂ := (1 / 2 : ℂ) • zeroLocusGt (elimInProof_5 c)

theorem valueEqZero_447 (m : Fin g → ℤ) {j : Fin g} (h : Odd (m j)) :
    ∑ β : Fin g → Fin 2, ex (hb β ⬝ᵥ zeroLocusGt m) = 0 := by
  obtain ⟨k, hk⟩ := h
  have := Fintype.prod_sum (fun i (b : Fin 2) => ex (1 / 2 * (b : ℕ) * m i))
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
    rw [Fin.sum_univ_two, mulOneMulRightCancelEq (a := _ * (_ : Fin 2).1 * _) (b := 0) 0 (by simp), oneIdentity,
      mulOneMulRightCancelEq (b := 1 / 2) k (by simp [hk]; ring), ex, show 2 * Real.pi * I * (1 / 2) = Real.pi * I by ring,
      exp_pi_mul_I, add_neg_cancel])] at this
  rw [this]
  simp [ex, dotProduct, Finset.mul_sum, exp_sum, matrixMatrixEq, elimInProof_5]

theorem hasDerivAtGtEval : HasDerivAtCondition_2 := by
  intro g τ h
  refine ⟨fun c => ex ((elimInProof_5 (c ∘ .inl) ⬝ᵥ elimInProof_5 (c ∘ .inr) : ℤ) / 2), fun c => expPiMulIEq _, fun x y z w => ?_⟩
  let φ : (Fin g → Fin 2) × ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.2.1.1 - elimInProof_5 p.1, p.2.1.1 - p.2.2.1 - p.2.2.2), p.2.1.1 - p.2.1.2 - p.2.2.2, p.2.1.1 - p.2.1.2 - p.2.2.1)
  have hφ : φ.Bijective := by
    constructor
    · rintro ⟨α, ⟨a, b⟩, c, d⟩ ⟨α', ⟨a', b'⟩, c', d'⟩ h
      simp only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, elimInProof_5, ← forall_and, Fin.ext_iff] at h ⊢
      intro i
      have := h i
      have := (α i).2
      have := (α' i).2
      omega
    · rintro ⟨⟨a, b⟩, c, d⟩
      have : ∀ i, ∃ (α : Fin 2) (p q r s : ℤ), (p - (α : ℕ) = a i ∧ p - r - s = b i) ∧ p - q - s = c i ∧ p - q - r = d i := by
        intro i
        obtain ⟨k, h | h⟩ := Int.even_or_odd' (a i + b i + c i + d i)
        · exact ⟨0, a i, k - c i - d i, k - b i - d i, k - b i - c i, by simp; omega⟩
        · exact ⟨1, a i + 1, k + 1 - c i - d i, k + 1 - b i - d i, k + 1 - b i - c i, by simp; omega⟩
      choose α p q r s h using this
      refine ⟨⟨α, ⟨p, q⟩, r, s⟩, ?_⟩
      simpa only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, elimInProof_5, ← forall_and] using h
  have S := summableGtTerm h
  have L := (Equiv.ofBijective φ hφ).hasSum_iff.2 ((hasSumGtSum_2 (S (fderivEqZero x)) (S (fderivEqZero y)) (S (fderivEqZero z)) (S (fderivEqZero w))).mul_left (2 ^ g))
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  simp only [intermediateFieldIdentity_9]
  refine (L.prod_fiberwise fun α => ?_).unique (hasSum_fintype _)
  clear L
  have c1 : ∀ v : idealMvPowerSeries_2 g → ℝ, fderivEqZero ((1 / 2 : ℝ) • v) = (1 / 2 : ℂ) • fderivEqZero v := fun v => funext fun i => by simp [fderivEqZero]
  have c2 : ∀ u v : idealMvPowerSeries_2 g → ℝ, fderivEqZero (u - v) = fderivEqZero u - fderivEqZero v := fun u v => funext fun _ => ofReal_sub _ _
  have c3Impl : ∀ β p, ThetaFunctions.subringInProof_7 (-J (Fin g) ℤ) (ThetaFunctions.mulMemOfReal ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) (intermediateFieldInProof_9 τ) p =
      ∑' k, ex (hb β ⬝ᵥ zeroLocusGt k - hb β ⬝ᵥ hb α / 2) * matrixGtEval τ (fderivEqZero p) (zeroLocusGt k - hb α) := fun β p => by
    rw [trdegIdentity, show fderivEqZero (ThetaFunctions.mulMemOfReal ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) = Sum.elim (hb β) (hb α) by
      ext (i | i) <;> simp [fderivEqZero, ThetaFunctions.mulMemOfReal, elimInProof_5, matrixMatrixEq, div_eq_inv_mul], intermediateFieldInProof_2, ← tsum_mul_left]
    simp only [subringIdentityEqMul_6]
  have S' : ∀ β y, Summable fun k => ‖ex (hb β ⬝ᵥ zeroLocusGt k - hb β ⬝ᵥ hb α / 2) * matrixGtEval τ y (zeroLocusGt k - hb α)‖ := fun β y => by
    simp only [← subringIdentityEqMul_6]
    simpa only [norm_mul] using (S _).mul_left _
  have ofNatCond : ∀ β (a b c d : Fin g → ℤ) (A B C D : ℂ), ex ((elimInProof_5 β ⬝ᵥ elimInProof_5 α : ℤ) / 2) *
      (ex (hb β ⬝ᵥ zeroLocusGt a - hb β ⬝ᵥ hb α / 2) * A * (ex (hb β ⬝ᵥ zeroLocusGt b - hb β ⬝ᵥ hb α / 2) * B) *
      (ex (hb β ⬝ᵥ zeroLocusGt c - hb β ⬝ᵥ hb α / 2) * C * (ex (hb β ⬝ᵥ zeroLocusGt d - hb β ⬝ᵥ hb α / 2) * D))) =
      ex (hb β ⬝ᵥ zeroLocusGt (a + b + c + d)) * (A * B * (C * D)) := by
    intro β a b c d A B C D
    rw [mul_mul_mul_comm _ A, mul_mul_mul_comm _ C, mul_mul_mul_comm _ (A * B), ← mul_assoc, ← dotProductIsSymmEq]
    simp only [← addEqMul, map_add, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    congr 2
    ring
  simp only [c3Impl, c1, c2, addIdentity_951]
  let ψ : ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.1.1 + p.1.1 - p.1.2 - p.2.1 - p.2.2, p.1.2), p.2)
  have hψ : ψ.Injective := by
    rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ h
    simp only [ψ, Prod.mk.injEq, funext_iff, Pi.sub_apply, Pi.add_apply, ← forall_and] at h ⊢
    exact fun i => by have := h i; omega
  refine HasSum.congr_fun ((hψ.hasSum_iff fun ⟨⟨a, b⟩, c, d⟩ hk => ?_).2 (hasSum_sum fun β _ =>
    (hasSumGtSum_2 (S' β _) (S' β _) (S' β _) (S' β _)).mul_left _)) fun ⟨⟨a, b⟩, c, d⟩ => ?_
  · obtain ⟨j, hj⟩ : ∃ j, Odd ((a + b + c + d) j) := by
      by_contra! H
      choose m hm using fun j => Int.not_odd_iff_even.1 (H j)
      exact hk ⟨((m, b), c, d), by simp [ψ, show m + m = a + b + c + d from (funext hm).symm]; abel⟩
    refine (Finset.sum_congr rfl fun β _ => ofNatCond β _ _ _ _ _ _ _ _).trans ?_
    rw [← Finset.sum_mul, valueEqZero_447 _ hj, zero_mul]
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun β _ => ofNatCond β _ _ _ _ _ _ _ _).symm
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun β _ => (mulOneMulRightCancelEq (b := 0) (elimInProof_5 β ⬝ᵥ a) (by
      simp only [ψ, ← dotProductIsSymmEq, map_add, map_sub, dotProduct_add, dotProduct_sub, smul_dotProduct, smul_eq_mul]
      ring)).trans oneIdentity]
    refine congrArg₂ _ (by simp) ((addEqMul_61 τ _ _ _ _ _ _ _ _).symm.trans ?_)
    congr 3 <;> simp only [Equiv.ofBijective_apply, φ, ψ, hb, map_add, map_sub] <;> module

end SiegelModularVarieties.MumfordTateBounds
