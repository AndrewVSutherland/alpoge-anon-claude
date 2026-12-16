import P.PadicFrobeniusMethod.FrobeniusEigenvalues.InjInjectivePadicValNatData
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.NatAbsLeMul
import P.PadicFrobeniusMethod.EffectiveInputBounds.MatrixTopCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.IdealSpanIdentity
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.A
open Matrix Finset Polynomial PureShimura.L Module NumberField H IntermediateField
open Real (log log_le_log log_pow log_mul log_le_self log_le_sub_one_of_pos log_natCast_nonneg log_intCast_nonneg log_abs log_prod
  log_nonneg)
section
variable {F Γ : Type} [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
end
theorem nLePow_14 (m e n W c : ℕ) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 m).depGt ((PureShimuraBounds.Y.subringInProof_5 e).depGt ((PureShimuraBounds.Y.subringInProof_5 n).depGt ((PureShimuraBounds.Y.subringInProof_5 W).depGt (PureShimuraBounds.Y.subringInProof_5 c))))) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (K : ℕ) => ∀ a b d l t q : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ t → 0 ≤ d + l → d ≤ m → t ≤ (n + 1 : ℕ) * a + n + W →
    l ≤ (m ^ e : ℕ) * t → q ≤ (d + l + (b + t) + 2) ^ c → q ≤ (a + b + 2) ^ K :=
  ⟨_, fun a b d l t q a0 b0Impl t0 d0 hd ht hl hq =>
    have z : 2 ≤ a + b + 2 := by linarith
    have T := ((((Le.c z (n + 1)).mul (j := 1) ⟨z, a0, by linarith⟩).add (Le.c z n)).add (Le.c z W)).subringLinearMap t0 ht
    hq.trans ((((((Le.c z m).add ((Le.c z (m ^ e)).mul T)).add (Le.add (i := 1) ⟨z, b0Impl, by linarith⟩ T)).add (Le.c z 2)).subringLinearMap
      (b := d + l + (b + t) + 2) (by linarith) (by rw [Nat.cast_two]; linarith)).pow c).2.2⟩
theorem logBound_260 (wr : CharZeroCastCondition) (auImpl : SpecialPointFrobenius.DetMatrixCondition_2) (f1 : ThetaFunctions.hcoordEach) (hasDerivAtEqEta : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition) (valuationBound_5 : PureShimuraBounds.EffectiveWitnesses.AnalyticAtFderivCondition_3) (ch : E.MatrixTopCondition_2) (D : Dt) : PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 D) (PureShimuraBounds.Y.mvPolynomialInProof_3 3) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 D) (PureShimuraBounds.Y.mvPolynomialInProof_3 3) PureShimuraBounds.Y.subringInProof_5 fun (c' : ℕ) =>
    ∀ 𝔱 x δ (N j : ℕ), DetTopCondition_2 D 𝔱 x → DetTopCondition D 𝔱 δ → (∀ z, δ *ᵥ z = z → z ∈ 𝔱) → 0 < N → IsIntegral ℤ ((N : ℚ) • δ) → SubgroupZModCondition.MvPolynomialIsHomogeneousCondition_2 (N ^ j) δ →
      ∃ π, diagonalFMembership 𝔱 π ∧ ∀ r : ℕ, 0 < r → ∃ q, InjInjectivePadicValNatData D c π q ∧ ¬ q ∣ r ∧ (q : ℝ) ≤ (log N + log r + 2) ^ c' := by
  classical
  obtain ⟨c, hc⟩ := idealSpanIdentity_18 wr D
  obtain ⟨e, he⟩ := valuationBound_5
  obtain ⟨cH, ch⟩ := ch
  have submoduleInProof_24 : 0 < (2 * c).factorial * (isKillingDistinct D.L ℤ).det.natAbs := mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z =>
    detNeZero (R := ℚ) D.mem ((Int.cast_det (isKillingDistinct D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))
  have := PureShimuraBounds.Y.RelativeInequalityAt.differentiableOnGtEval (show Fintype.card (I c) ≤ 2 * c + 1 by rw [Fintype.card_coe, Int.card_Icc]; omega)
  refine ⟨c, (nLePow_14 (Fintype.card (I c → I c)) e D.n ((2 * c).factorial * (isKillingDistinct D.L ℤ).det.natAbs) cH).instMaxInProof
    fun K hK 𝔱 x δ N j mt i f inlInr_2 g totalDegreeIffEval => ?_⟩
  obtain ⟨π, R, ν, pj, intermediateFieldFrame, subalgebraInProof_9, t⟩ := proj auImpl mt i f inlInr_2 g
  obtain ⟨h, E, H, e0⟩ := hc 𝔱 x π mt pj
  refine ⟨π, pj, fun r tendstoGtAtTop => ?_⟩
  have Hσ := fun σ : ℂ ≃+* ℂ => (mapMatrixIff_2 σ.toRingHom).2 H
  have hEquiv : ∀ σ : ℂ ≃+* ℂ, σ.toRingHom.mapMatrix (E 0) = E 0 := fun σ => e0 ▸ Matrix.ext fun a b => map_ratCast σ _
  choose u hIntegralClosureEqAddMem hu using fun σ => H.subalgebraGt (Hσ σ) (hEquiv σ)
  obtain ⟨k, _, -, k1Impl, k2Impl⟩ := f1 ⊥ _ h (univ.image fun w : I c → I c => Function.invFun (ad D.L ℂ) (∑ i, (w i : ℤ) • E i))
    fun σ _ => mem_image.2 ⟨fun i => ⟨u σ i, hIntegralClosureEqAddMem σ i⟩, mem_univ _, (congrArg _ (by
      rw [← mul_one (ad _ _ _), ← H.sum, mul_sum, ← sum_coe_sort (I c)]
      exact sum_congr rfl fun i _ => ((hu σ i.1).trans (Int.cast_smul_eq_zsmul _ _ _)).symm)).trans
        (Function.leftInverse_invFun (injectiveLieAlgebra D.mem) _)⟩
  have le : adjoin ℚ (Set.range h) ≤ k := adjoin_le_iff.2 (Set.range_subset_iff.2 k2Impl)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  have dg := (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
    (k1Impl.trans (Nat.mul_le_mul IntermediateField.finrank_bot.le card_image_le))
  have heightLeExp : ∀ a, h a ∈ adjoin ℚ (Set.range h) := fun a => subset_adjoin _ _ ⟨a, rfl⟩
  have fx : ∀ σ : ℂ ≃+* ℂ, σ.toRingHom ∘ h = h → ∀ b ∈ adjoin ℚ (Set.range h), σ b = b := fun σ s b m =>
    adjoin_le_subfield ℚ _ (K := σ.toRingHom.eqLocusField (.id ℂ)) (Set.range_subset_iff.2 fun a => map_ratCast σ a)
      (Set.range_subset_iff.2 (congrFun s)) m
  generalize adjoin ℚ (Set.range h) = L at this dg heightLeExp fx
  haveI : NumberField L := {}
  have R1Impl := Int.natAbs_pos.2 intermediateFieldFrame
  have valuationLtOne := fun (F Γ : Type) [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) h E
    (H : CastCharZeroIntegerData D.L c h E) e => algebIdentity v H e totalDegreeIffEval t
  have lt : log (N * R.natAbs * ((2 * c).factorial * (isKillingDistinct D.L ℤ).det.natAbs) : ℕ) ≤ (D.n + 1 : ℕ) * log N + D.n +
      ((2 * c).factorial * (isKillingDistinct D.L ℤ).det.natAbs : ℕ) := by
    have := log_le_log (Nat.cast_pos.2 R1Impl) (Nat.cast_le.2 subalgebraInProof_9)
    have l2Impl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos two_pos) (D.n.cast_nonneg (α := ℝ))
    generalize (2 * c).factorial * _ = W at submoduleInProof_24
    rw [Nat.cast_pow, log_pow, Nat.cast_mul, Nat.cast_two, log_mul two_ne_zero (by positivity)] at this
    rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), Nat.cast_succ]
    linarith [log_le_self (W.cast_nonneg (α := ℝ))]
  have r1 := mul_pos (mul_pos inlInr_2 R1Impl) submoduleInProof_24
  generalize N * R.natAbs * _ = r₁ at valuationLtOne lt r1
  have un : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr L → q ∣ r₁ := fun q qp d => by_contra fun nd => by
    obtain ⟨O, σ, v, valuationLtOne_6, b, b1Impl, b2Impl⟩ := hasDerivAtEqEta _ q qp d
    obtain ⟨g1, -, g2⟩ := valuationLtOne _ _ O.valuation h E H e0 (maximalIdealEqOne _ qp v nd)
    exact b2Impl (fx σ (injectiveLieAlgebra D.mem (H.distIdentity_6 _ (Hσ σ) (hEquiv σ) g2 fun a => valuationLtOne_6 _
      (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, heightLeExp a⟩ : L))) ((O.valuation_le_one_iff _).1 (g1 a)))) b b1Impl)
  obtain ⟨q, Q, qp, nd, hQ, hn, -, l⟩ := ch L L 1 (r * r₁) (mul_pos tendstoGtAtTop r1)
  haveI := Fact.mk qp
  have n1 : ¬ q ∣ r₁ := fun z => nd (z.mul_left r)
  obtain ⟨ι⟩ := supIdentity (fun d => n1 (un q qp d)) (Ideal.IsMaximal.under _ Q) hn
  have matrixSumApply := H.zModIff (S := L.toSubfield.toSubring) (fun k _ => L.inv_mem (intCast_mem L k)) heightLeExp
  have H' := (mapMatrixIff_2 ι).2 ((mapMatrixIff_2 (algebraMap L ℂ) (h := fun a => ⟨_, heightLeExp a⟩) (E := fun i => of fun a b => ⟨_, matrixSumApply i a b⟩)).1 H)
  have e1 : ι.mapMatrix (of fun a b => (⟨_, matrixSumApply 0 a b⟩ : L)) = idealSpan_3 ℚ_[q] π := Matrix.ext fun a b =>
    (congrArg ι (Subtype.ext ((congrFun₂ e0 a b).trans (map_ratCast (algebraMap L ℂ) _).symm))).trans (map_ratCast ι (π a b))
  have logLeNatAbs : ∀ q : ℕ, 0 ≤ log q := log_natCast_nonneg
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at l
  refine ⟨q, ⟨_, _, _, H', e1, (valuationLtOne _ _ NormedField.valuation _ _ H' e1 (maximalIdealEqOne _ qp (Padic.norm_p_lt_one (p := q)) n1)).2.1⟩,
    fun z => nd (z.mul_right _), hK _ _ _ _ _ _ (logLeNatAbs _) (logLeNatAbs _) (logLeNatAbs _) (add_nonneg (Nat.cast_nonneg _) (by
      rw [log_abs]; exact log_intCast_nonneg _)) (by exact_mod_cast dg.trans_eq (one_mul _)) lt ((he L).trans (mul_le_mul
        (by exact_mod_cast Nat.pow_le_pow_left (dg.trans_eq (one_mul _)) e) ?_ (sum_nonneg fun q _ => logLeNatAbs q) (Nat.cast_nonneg _))) l⟩
  refine (sum_le_sum_of_subset_of_nonneg (fun q m => Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors m, un q
    (Nat.prime_of_mem_primeFactors m) (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors m)), r1.ne'⟩) fun q _ _ => logLeNatAbs q).trans ?_
  have p0 := fun q (m : q ∈ r₁.primeFactors) => Nat.pos_of_mem_primeFactors m
  rw [← log_prod fun q m => Nat.cast_ne_zero.2 (p0 q m).ne', ← Nat.cast_prod]
  exact log_le_log (Nat.cast_pos.2 (prod_pos p0)) (Nat.cast_le.2 (Nat.le_of_dvd r1 r₁.prod_primeFactors_dvd))
end PureShimura.PadicFrobenius.A
