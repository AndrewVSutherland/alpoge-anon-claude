import P.IntegralShimuraModels.FrobeniusCongruences.CastIdentity
import P.IntegralShimuraModels.FrobeniusCongruences.CommuteOneLeft

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.HeckeFrobenius.X
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.IntegralExpansions NumberField
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial isAlgebraicIff idealEqFinrank)
theorem canonicalHeightsMemPts {F : ℕ → ℕ} (g : PureShimuraBounds.submoduleCompletion F) (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (topSubmodule : PureShimuraBounds.M.ValuationPrimesSubmoduleCondition F) : PureShimuraBounds.M.SubringValuationPrimesCondition (PureShimuraBounds.casesZero F) := by
  intro D M R sd lm tiImpl
  have ch := g.subMemSubmodule sd.1
  have lv := fun N => (canonicalHeights D N).1
  let G := (fun γ : memPts D.n => γ.1 ^ 1) '' D.subMembership M
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ F (F R) ∧ ∀ (A : Type) [CommRing A] W, (∀ g ∈ onePointSubfield A '' G, Commute W g) →
      ∀ x, Commute W ((c : A) • ad D.L A x) := by
    refine ⟨(F R).factorial, Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _), g.cardEqAlgebraMap (F R), fun A _ W h x => ?_⟩
    rw [ad, Finset.smul_sum]
    refine .sum_right _ _ _ fun i _ => ?_
    obtain ⟨s, c, q, r⟩ := topSubmodule D M R sd lm tiImpl i
    choose! z hz using fun γ (m : γ ∈ s) => show ∃ z : ℤ, (z : ℚ) = (((F R).factorial : ℕ) : ℤ) * c γ by
      obtain ⟨w, e⟩ := Nat.dvd_factorial (c γ).pos ((PureShimuraBounds.K.ForAllDataInProof.denIsIntegral _ _ (PureShimuraBounds.M.pNeNatDegree_3 (q γ m).2)).2.2.2.2.2.2 _ rfl).1
      exact ⟨w * (c γ).num, by rw [e, Int.cast_mul, ← Rat.den_mul_eq_num]; push_cast; ring⟩
    generalize (((F R).factorial : ℕ) : ℤ) = t at hz
    have : t • D.L.c i = ∑ γ ∈ s, z γ • γ.1 := injectiveInProof_5 (by
      rw [map_zsmul, ← show ad D.L ℚ (Pi.single i 1) = onePointSubfield ℚ (D.L.c i) by simp [ad, Pi.single_apply], r, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun γ m => by
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ t, ← Int.cast_smul_eq_zsmul ℚ (z γ), hz γ m, smul_smul]; rfl)
    rw [smul_comm, Int.cast_smul_eq_zsmul, show t • (D.L.c i).map Int.cast = _ from (map_zsmul (onePointSubfield A) t _).symm, this, map_sum]
    refine (Commute.sum_right _ _ _ fun γ m => ?_).smul_right _
    rw [map_zsmul]
    exact (h _ ⟨_, ⟨γ, (q γ m).1, pow_one _⟩, rfl⟩).smul_right _
  have c2 := PureShimuraBounds.M.detBound_6 g (show PureShimuraBounds.ContainsSpecialLinearImpl (F R) from ch.1.trans ch.2.1) (sd.2.1.1.trans ch.2.1) (E := isKillingDistinct D.L ℤ) (PureShimuraBounds.M.detBound_3 g sd)
  replace c2 : ((isKillingDistinct D.L ℤ).det * c).natAbs ≤ PureShimuraBounds.casesZero F R := (Int.natAbs_mul _ _).trans_le ((g.mul (F (F (F R))) c2).trans (by omega))
  have κ : ∀ (A : Type) [CommRing A], (isKillingDistinct D.L A).det = ((isKillingDistinct D.L ℤ).det : ℤ) := fun A _ => ((Int.castRingHom A).map_det (isKillingDistinct D.L ℤ)).symm
  replace c0 : (isKillingDistinct D.L ℤ).det * c ≠ 0 := mul_ne_zero (fun z => detNeZero (R := ℚ) D.mem (by simp [κ ℚ, z])) c0
  refine ⟨_, c2, Int.natAbs_pos.2 c0, fun p v a N₁ i δ u u' hp e1 ⟨t0, _, β, hβ, b, b', totalDegreeIffEval⟩ _ _ w zeroLocusGt => ?_⟩
  obtain ⟨Δ, d1⟩ : ∃ Δ, onePointSubfield ℚ Δ = p ^ i • δ := ⟨of fun a b => _, Matrix.ext fun a b =>
    (Rat.coe_int_num_of_den_eq_one (totalDegreeIffEval a b).1).trans (nsmul_eq_mul _ _).symm⟩
  obtain ⟨Δ', d2⟩ : ∃ Δ, onePointSubfield ℚ Δ = p ^ i • β := ⟨of fun a b => _, Matrix.ext fun a b =>
    (Rat.coe_int_num_of_den_eq_one (totalDegreeIffEval b a).2).trans (nsmul_eq_mul _ _).symm⟩
  have k : ∀ (A : Type) [CommRing A] (N : ℕ) (π : FlipCondition D.n A), 0 < N → (N : A) = 0 → (∀ v, Commute π (ad D.L A v)) → Commute π (onePointSubfield A (u N)) →
      Commute π (onePointSubfield A Δ') → (∀ γ ∈ D.subMembership M, Commute π (onePointSubfield A γ.1) ∧ ∃ d d' : memPts D.n, onePointSubfield A ((d⁻¹ * γ ^ 1).1 - 1) * π = 0 ∧ algebraMapIffMul d' * δ = δ * algebraMapIffMul d ∧
        onePointSubfield A (u N * d.1 - d'.1 * u N) * π = 0) → onePointSubfield A (((isKillingDistinct D.L ℤ).det * c * (p ^ i) ^ 5) • (p ^ i • u N - Δ)) * π = 0 := fun A _ N π inlInr_2 z p1 p2 p3Impl h => by
    have j : ∀ {Δ Δ' δ β}, onePointSubfield ℚ Δ = p ^ i • δ → onePointSubfield ℚ Δ' = p ^ i • β → δ * β = (1 : FlipCondition D.n ℚ) → onePointSubfield A Δ * onePointSubfield A Δ' = ((p ^ i : ℕ) : A) ^ 2 • 1 :=
      fun {Δ Δ' _ _} a b c => by
        rw [← map_mul, show Δ * Δ' = (p ^ i) ^ 2 • 1 from injectiveInProof_5 (by rw [map_mul, a, b, smul_mul_smul_comm, c, map_nsmul, map_one, sq]),
          map_nsmul, map_one, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    have := sMemEval (hc A) (mulEqOne_79 w inlInr_2 z).2 (mulEqOne_79 w inlInr_2 z).1 (j d1 d2 b') (j d2 d1 b) (linearIndependentMemSubmodule fun x => congrArg _ (injectiveInProof_5 (by
      rw [map_nsmul, map_mul, map_mul, RingHom.mapMatrix_apply _ (ad _ _ _), RingHom.mapMatrix_apply _ (ad _ _ _), ← subIff_2, ← subIff_2, ← valuationStrictBound,
        ← RingHom.mapMatrix_apply, d2, smul_mul_assoc, hβ.1, smul_mulVec, matrixIdentity_13 (_ • _), map_nsmul, smul_mul_smul_comm, smul_smul]; rfl)))
      p1 p2 p3Impl (by
        rintro _ ⟨_, ⟨γ, m, rfl⟩, rfl⟩
        obtain ⟨c, d, d', e1, e2, e3Impl⟩ := h γ m
        refine ⟨map_pow (onePointSubfield A) _ _ ▸ c.pow_right 1, onePointSubfield A d.1, onePointSubfield A d'.1, ?_, ?_, by rwa [map_sub, map_mul, map_mul, sub_mul, sub_eq_zero] at e3Impl⟩
        · have := congrArg (onePointSubfield A d.1 * ·) e1
          simp only [← mul_assoc, ← map_mul, mul_sub, Units.val_mul, Units.mul_inv, one_mul, mul_one, mul_zero] at this
          rwa [map_sub, sub_mul, sub_eq_zero, eq_comm] at this
        · rw [← map_mul, ← map_mul, show d'.1 * Δ = Δ * d.1 from injectiveInProof_5 (by
            rw [map_mul, map_mul, d1, mul_smul_comm, smul_mul_assoc]; exact congrArg _ e2)])
    rw [map_zsmul, map_sub, map_nsmul, smul_mul_assoc, ← Int.cast_smul_eq_zsmul A, ← Nat.cast_smul_eq_nsmul A, ← this, κ A]
    congr 1; simp
  refine ⟨fun N inlInr_2 h => ?_, fun h j x x1 x2Impl l => ?_⟩
  · have n1 : N₁ ≠ 0 := fun z => c0 (by simpa [z] using e1)
    have n0 := mul_pos inlInr_2 (Nat.pos_of_ne_zero n1)
    obtain ⟨s, N', q, r⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0.ne' p hp.one_lt.ne'
    have z : ((N * N₁ : ℕ) : ZMod N') = 0 := by simp [r]
    have := k _ _ 1 n0 z (fun _ => .one_left _) (.one_left _) (.one_left _) fun γ m => ⟨.one_left _, by
      obtain ⟨d, d', e1, e2, ⟨k, Z, e3Impl⟩, -⟩ := h γ m
      refine ⟨d, d', by rw [map_sub, matrixSubEqZeroEq_4 z ((lv _ _).1 e1.1).2, sub_self, zero_mul], e2, ?_⟩
      rw [pow_zero, mul_one, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at e3Impl
      have := congrArg (onePointSubfield (ZMod N')) (injectiveInProof_5 (a₁ := p ^ k • (u _ * d.1 - d'.1 * u _)) (a₂ := (N * N₁) • Z) (by
        rw [map_nsmul, map_nsmul, map_sub, map_mul, map_mul]; exact e3Impl))
      rwa [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod N'), ← Nat.cast_smul_eq_nsmul (ZMod N'), z, zero_smul,
        ((ZMod.isUnit_iff_coprime _ _).2 ((hp.coprime_iff_not_dvd.2 q).pow_left k)).smul_eq_zero, ← mul_one (onePointSubfield _ _)] at this⟩
    rw [mul_one] at this
    choose Z hZImpl using fun x y => show (N : ℤ) ∣ p ^ s * p ^ a * (p ^ i) ^ 5 * (Δ x y - p ^ i * u N x y) by
      have t := mul_dvd_mul_left ((p : ℤ) ^ s) (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (padicIntIffValuation this x y)).trans
        (mul_dvd_mul_right (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _) _))
      rw [← Nat.cast_pow, ← Nat.cast_mul, ← r, e1, Nat.cast_mul] at t
      refine (mul_dvd_mul_iff_right (Nat.cast_ne_zero.2 n1)).1 ?_
      convert ((mul_dvd_mul_right ((w.zModIdentity N _ n0 (dvd_mul_right _ _)).1 x y) N₁).mul_left (-(p ^ s * p ^ a * (p ^ i) ^ 6))).sub t using 1
      simp only [Matrix.sub_apply, Matrix.smul_apply]; simp; ring
    refine ⟨s + a + i * 6, of Z, Matrix.ext fun x y => ?_⟩
    have a1 := congrArg (Int.cast : ℤ → ℚ) (hZImpl x y)
    have a2 := padicIntIffValuation d1 x y
    simp at a1 a2 ⊢
    rw [← a1, a2]; ring
  obtain ⟨N, ι, _, y, z, inlInr_2, h1, h2⟩ := proj epImpl D
  obtain ⟨s, N', q, r⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero (Int.natAbs_ne_zero.2 c0) inlInr_2.ne') p hp.one_lt.ne'
  obtain ⟨J, hJImpl⟩ : ∃ J, J = j + (s + i * 6) := ⟨_, rfl⟩
  let π : FlipCondition D.n v.V := ∑ k, (⟨_, SubmoduleMatrixCondition_3.monicEqZero_2 v.V (h1 k).1⟩ : v.V) • onePointSubfield _ (z k)
  let f := Ideal.Quotient.mk (Ideal.span {(p : v.V) ^ J})
  have m : ∀ {A : Type} [CommRing A] (g : v.V →+* A), (∀ B, g.mapMatrix (onePointSubfield _ B : FlipCondition D.n _) = onePointSubfield A B) ∧
      g.mapMatrix π = ∑ k, g ⟨_, SubmoduleMatrixCondition_3.monicEqZero_2 v.V (h1 k).1⟩ • onePointSubfield A (z k) := fun g =>
    ⟨fun B => Matrix.ext fun _ _ => by simp, Matrix.ext fun _ _ => by simp [π, Matrix.sum_apply]⟩
  obtain ⟨h2, h3, h4⟩ := h2 _ (m v.V.subtype).2
  have z0 : ((p ^ J : ℕ) : _ ⧸ Ideal.span {(p : v.V) ^ J}) = 0 := by
    rw [← map_natCast f, Nat.cast_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have cm : ∀ B, Commute (v.V.subtype.mapMatrix π) (idealEqFinrank (onePointSubfield ℚ B)) → Commute (f.mapMatrix π) (onePointSubfield _ B) := fun B c => (m f).1 B ▸ Commute.map
    (map_injective Subtype.val_injective (show v.V.subtype.mapMatrix _ = v.V.subtype.mapMatrix _ by
      rw [map_mul, map_mul, (m _).1]; convert c.eq <;> (ext; simp))) _
  have off : ∀ α β B, subalgebraMvPolynomial v D J α β → onePointSubfield ℚ B = α - β → onePointSubfield _ B * f.mapMatrix π = 0 := fun α β B o e => Matrix.ext fun a b => by
    obtain ⟨t, t1, t2⟩ := o ((v.V.subtype.mapMatrix π).col b) (fun a => (π a b).2) (fun y m => funext fun a => padicIntIffValuation (h3 y m) a b) a
    rw [← (m f).1, ← map_mul]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨⟨t, t1⟩, Subtype.ext ?_⟩)
    simpa [← e, mulVec, dotProduct, mul_apply] using t2
  have := k _ _ (f.mapMatrix π) (pow_pos hp.pos J) z0 (fun x => (m f).2 ▸ .sum_left _ _ _ fun k _ => (commuteCast (h1 k).2 x).smul_left _)
    ((m f).2 ▸ .sum_left _ _ _ fun k _ => Commute.smul_left (show _ = _ by
      rw [← map_mul, ← map_mul, matrixSubEqZeroEq_4 z0 (zeroLocusGt _ (h1 k).2 _ (pow_pos hp.pos J))]) _)
    (cm _ (by rw [d2, show idealEqFinrank (p ^ i • β) = p ^ i • idealEqFinrank β from map_nsmul (Rat.castHom ℂ).mapMatrix _ β]; exact (h2 _ _ b hβ).smul_right _)) fun γ a =>
      ⟨cm _ (h2 _ _ (idealIdentityIdentity γ).1 ((canonicalHeights D M).2 γ ((lv _ _).1 a).1).2.2), by
        obtain ⟨d, d', e1, e2, -, e3Impl⟩ := h J γ a
        rw [one_mul] at e3Impl
        exact ⟨d, d', off _ _ _ e1.2 (by rw [map_sub, map_one]; rfl), e2, off _ _ _ e3Impl (by rw [map_sub, map_mul, map_mul]; rfl)⟩⟩
  rw [← (m f).1, ← map_mul] at this
  choose t ht using fun a b => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (padicIntIffValuation this a b))
  choose Z hZImpl using (w.zModIdentity (p ^ j) _ (pow_pos hp.pos J) (pow_dvd_pow p (hJImpl ▸ le_self_add))).1
  have a1 := congrFun (congrArg (fun B => v.V.subtype.mapMatrix B *ᵥ x) (Matrix.ext ht : _ = (p : v.V) ^ J • of t)) l
  rw [map_mul, (m _).1, ← mulVec_mulVec, h4 x x2Impl] at a1
  have a2 : ∀ b, (Δ l b : ℂ) = p ^ i * δ l b := fun b => by simpa using congrArg (Rat.cast : ℚ → ℂ) (padicIntIffValuation d1 l b)
  have a3 : ∀ b, (u (p ^ j) l b : ℂ) = p ^ j * Z l b + u (p ^ J) l b := fun b => by
    simpa [sub_eq_iff_eq_add] using congrArg (Int.cast : ℤ → ℂ) (hZImpl l b)
  obtain ⟨ε, a4Impl⟩ := Int.dvd_natAbs.2 (dvd_refl ((isKillingDistinct D.L ℤ).det * c))
  have ackBound_2 := congrArg (fun a : ℕ => ((a : ℤ) : ℂ)) r
  simp only [Nat.cast_mul, a4Impl] at ackBound_2
  have n0 : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun z => q (z ▸ dvd_zero p)
  refine ⟨∑ b, -(ε * (N' : ℂ)⁻¹ * t l b + Z l b) * x b, sum_mem fun b _ => mul_mem (neg_mem (add_mem (mul_mem (mul_mem (intCast_mem _ _)
    (distLeAdd.T.inv_mem' _ (isUnitIffEval hp v.lt q).not_lt)) (t l b).2) (intCast_mem _ _))) (x1 b), mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (s + i * 6)
      (Nat.cast_ne_zero.2 hp.ne_zero)) n0) ?_⟩
  rw [← sub_eq_zero, ← mul_zero (-ε : ℂ), ← sub_eq_zero.2 a1]
  simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [RingHom.mapMatrix_apply, map_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp [a2, a3] at ackBound_2 ⊢
  rw [show (p : ℂ) ^ J = p ^ j * p ^ (s + i * 6) by rw [hJImpl, pow_add]]
  linear_combination (p ^ i) ^ 6 * (u (p ^ J) l b - δ l b) * x b * ackBound_2 + p ^ (s + i * 6) * p ^ j * ε * t l b * x b * mul_inv_cancel₀ n0

end PureShimura.HeckeFrobenius.X
