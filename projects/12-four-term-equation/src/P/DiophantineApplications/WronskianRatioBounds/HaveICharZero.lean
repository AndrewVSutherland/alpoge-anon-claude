import P.DiophantineApplications.WronskianRatioBounds.InjectiveGt
import P.DiophantineApplications.WronskianRatioBounds.PowStrictBound
import P.DiophantineApplications.WronskianRatioBounds.MvPolynomialHaveI3
import P.DiophantineApplications.WronskianRatioBounds.SubgroupEquiv

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem mvPolynomialEqPow_12 (q : ℝ) (n m : ℕ) (h : q * n = m) : mvPolynomialInProof_3 q ^ n = (1 / 2) ^ m := by
  rw [mvPolynomialInProof_3, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]

theorem haveICharZero_11 : binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist := by
  intro K F _ _ _ _ _ _ D a ζ B C X L i h2 hζ hD hC hS hM hB coreInProof_100 hN hR pderivInProof_11 hCt flatAlgebraMap hcyc
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hFMembership : (algebraMap K F ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have hNormIdentity_59 : ‖ζ‖ = 1 := by
    have e := congrArg norm hζ
    rw [norm_pow, norm_neg, norm_one] at e
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by norm_num)).1 e
  have z0 : ζ ≠ 0 := fun z => by rw [z, norm_zero] at hNormIdentity_59; exact zero_ne_one hNormIdentity_59
  obtain ⟨p, q, ε, p0, q0, ε0, hPowIdentity_276, e0, e1, e3Impl⟩ : ∃ (p q : Fin 4) (ε : K), p ≠ 0 ∧ q ≠ 0 ∧ ε ≠ 0 ∧
      ‖ε‖ = 1 ∧ FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a 0 = a 0 ∧
      FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a 1 = algebraMap K F ε * a p ∧
      FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a 3 = algebraMap K F ε * a q := by
    fin_cases i
    · exact ⟨1, 3, 1, by decide, by decide, one_ne_zero, norm_one, rfl, by simp [FourTermEighthPowers.evalEqZero_3], by simp [FourTermEighthPowers.evalEqZero_3]⟩
    · exact ⟨2, 3, 1, by decide, by decide, one_ne_zero, norm_one, rfl, by simp [FourTermEighthPowers.evalEqZero_3], by simp [FourTermEighthPowers.evalEqZero_3]⟩
    · exact ⟨3, 1, ζ, by decide, by decide, z0, hNormIdentity_59, rfl, by simp [FourTermEighthPowers.evalEqZero_3], by simp [FourTermEighthPowers.evalEqZero_3]⟩
  set b := FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a with hb
  have constantCoeffEqAdd : FourTermEighthPowers.SubMatrixRelEqCases D b := by
    have h := (pderivInProof_11 K F D (C.S C.root).finsuppStrictBound (C.S C.root).δ0 a (algebraMap K F ζ) (by simpa using (C.S C.root).small)
      (C.S C.root).subgroupEquivIdentity hFMembership hS (i, false)).1
    simpa [FourTermEighthPowers.subMemSubmodule, FourTermEighthPowers.resultantIffRoots] using h
  have analyticAtGtPolynomial : ∀ j, a j ≠ 0 := hS.ne
  have hAlgebraMapNeMapNeZero_16 : algebraMap K F ε ≠ 0 := (map_ne_zero _).2 ε0
  have hMulDivMulLeftIdentity : b 1 / b 3 = a p * (a q)⁻¹ := by rw [e1, e3Impl, mul_div_mul_left _ _ hAlgebraMapNeMapNeZero_16, div_eq_mul_inv]
  obtain ⟨u, hu, hu0⟩ := InvMemClassProdEqMulTheory.placeLtOne_2 hD (constantCoeffEqAdd.ne 3) (constantCoeffEqAdd.atTopAlgebraMap 0 3 (by decide))
  have valueNeZero_50 : ∀ (v : Valuation F Γ) j, v (a j) ≠ 0 := fun v j => (Valuation.ne_zero_iff v).2 (analyticAtGtPolynomial j)
  have isUnitInProof_125 : u (algebraMap K F ε) = 1 := InvMemClassProdEqMulTheory.algebraMapEqOne_4 hu ε0
  have hByIdentity_730 : u (a 0) < u (a q) := by
    have h := mulStrictBound_3 hu0 ((Valuation.ne_zero_iff u).2 (constantCoeffEqAdd.ne 3))
    rw [← map_mul, div_mul_cancel₀ _ (constantCoeffEqAdd.ne 3), one_mul, e0, e3Impl, map_mul, isUnitInProof_125, one_mul] at h
    exact h
  have hq : u (a q) = maxCoordinateValuation u a := (max_eq_right hByIdentity_730.le).symm.trans (hM u hu 0 q q0.symm)
  have hp : u (a p) = maxCoordinateValuation u a := by
    have h := hM u hu 0 p p0.symm
    rcases le_total (u (a 0)) (u (a p)) with z | z
    · rwa [max_eq_right z] at h
    · rw [max_eq_left z] at h; exact absurd (h.trans hq.symm) hByIdentity_730.ne
  have hMulIdentity_518 : u (a p * (a q)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, hp, ← hq, mul_inv_cancel₀ (valueNeZero_50 u q)]
  have hNormOne : u (a 0) < u (a p) := hp ▸ hq ▸ hByIdentity_730
  have hMulIdentity_290 : ∀ j, u (a 0) < u (a j) → 1 < u (a j * (a 0)⁻¹) := fun j h => by
    have := mulStrictBound_3 h (inv_ne_zero (valueNeZero_50 u 0))
    rwa [mul_inv_cancel₀ (valueNeZero_50 u 0), ← map_inv₀, ← map_mul] at this
  obtain ⟨c, huc⟩ := InvMemClassProdEqMulTheory.injectiveGt hC hu (div_ne_zero (constantCoeffEqAdd.ne 0) (constantCoeffEqAdd.ne 3)) hu0 hMulIdentity_518.le
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hMulIdentity_518] at huc
    exact lt_irrefl _ huc
  have hBotIdentity : ∀ j, a j ∈ B := fun j => hB ⟨j, j, Or.inl rfl⟩
  obtain ⟨x, d, hmkImpl⟩ := coreInProof_100.marks u hu (by
    rcases lt_or_ge (u (a 0)) 1 with z | z
    · exact ⟨a 0, hBotIdentity 0, (InvMemClassProdEqMulTheory.primrecSuccPos hu (analyticAtGtPolynomial 0) z).ne'⟩
    · exact ⟨a q, hBotIdentity q, (InvMemClassProdEqMulTheory.primrecSuccNeg hu (analyticAtGtPolynomial q) (z.trans_lt hByIdentity_730)).ne⟩)
  set w := (C.S x).w d with hw
  have ha : ∀ j, a j ∈ FourTermEighthPowers.rangeEqTop D ((C.S x).δ d) a (algebraMap K F ζ) := fun j => by
    first
    | exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨j, rfl⟩)))
    | simp [FourTermEighthPowers.rangeEqTop]
  have mem : ∀ j k, a j * (a k)⁻¹ ∈ FourTermEighthPowers.algebraMapIff D ((C.S x).δ d) a (algebraMap K F ζ) := fun j k =>
    InvMemClassProdEqMulTheory.mulMemUnivImage_2 (by norm_num) (ha j) (ha k)
  have analyticAtEqDet : w (a p * (a q)⁻¹) = w (algebraMap K F c) := (hmkImpl.1 _ (mem p q)).2 c c0 huc
  have submoduleInProof_112 : ∀ j, u (a 0) < u (a j) → w (a 0) < w (a j) := fun j h => by
    have h1 : 1 < w (a j * (a 0)⁻¹) := lt_of_not_ge fun z => (not_le.2 (hMulIdentity_290 j h)) ((hmkImpl.1 _ (mem j 0)).1 z)
    have := mulStrictBound_3 h1 (valueNeZero_50 w 0)
    rwa [one_mul, map_mul, map_inv₀, inv_mul_cancel_right₀ (valueNeZero_50 w 0)] at this
  have hAlgebraMapIdentity_167 : w (algebraMap K F ε) = 1 := by
    rw [hw, eqOrNeNeZeroIffEq (C.S x) d ((C.S x).const d ε)]
    refine le_antisymm ?_ ?_
    · simpa using ((hN x) ε 1).2 (by rw [hPowIdentity_276, norm_one])
    · simpa using ((hN x) 1 ε).2 (by rw [hPowIdentity_276, norm_one])
  have h01Impl : w (b 0) < w (b 1) := by rw [e0, e1, map_mul, hAlgebraMapIdentity_167, one_mul]; exact submoduleInProof_112 p hNormOne
  have hAddNeZero_2 : w (b 0) < w (b 3) := by rw [e0, e3Impl, map_mul, hAlgebraMapIdentity_167, one_mul]; exact submoduleInProof_112 q hByIdentity_730
  have w2Impl : w 2 = (C.S x).finsuppStrictBound 2 := by
    rw [hw]; exact eqOrNeNeZeroIffEq (C.S x) d (by have h := (C.S x).const d 2; rwa [map_ofNat] at h)
  have hOneStrictBound_8 : w 2 < 1 := by rw [w2Impl]; simpa using (C.S x).small
  have hZImpl : FourTermEighthPowers.MaxNonnegativeFullCondition D w ((C.S x).δ d) b X := ((flatAlgebraMap x).1.2.2.2 d).1
  have hL : w 2 * FourTermEighthPowers.inlIdentityInr D w b ^ 2 ≤ X := by rw [w2Impl, hw, (flatAlgebraMap x).2.2.1 d]; exact hcyc x
  obtain ⟨f1, f2⟩ := powStrictBound_29 hOneStrictBound_8 constantCoeffEqAdd h01Impl hAddNeZero_2 hZImpl hL
  have hValuationDistinct_42 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (constantCoeffEqAdd.ne 3)
  have hAlgebraMapIdentity_202 : w (b 1) = w (algebraMap K F c) * w (b 3) := by
    rw [← analyticAtEqDet, e1, e3Impl, map_mul, map_mul, map_mul, hAlgebraMapIdentity_167, one_mul, one_mul, map_inv₀, inv_mul_cancel_right₀ (valueNeZero_50 w q)]
  have submoduleSubmoduleGt : w (algebraMap K F c) < 1 := aLtB_2 (by rw [one_mul, ← hAlgebraMapIdentity_202]; exact f1)
  have mvPolynomialSubmoduleMatrixGt : w 2 ≤ w (algebraMap K F c) ^ 4 := by
    refine aLeB_25 (c := w (b 3) ^ 4) ?_ (pow_ne_zero 4 hValuationDistinct_42)
    calc w (b 3) ^ 4 * w 2 = w 2 * w (b 3) ^ 4 := mul_comm _ _
      _ ≤ w (b 1) ^ 4 := f2
      _ = w (b 3) ^ 4 * w (algebraMap K F c) ^ 4 := by rw [hAlgebraMapIdentity_202, mul_pow, mul_comm]
  have wι : w (algebraMap K F c) = (C.S x).finsuppStrictBound (algebraMap K F c) := by
    rw [hw]; exact eqOrNeNeZeroIffEq (C.S x) d ((C.S x).const d c)
  have hNormEqBy_19 : ‖c‖ < 1 := by
    by_contra z
    push_neg at z
    have := ((hN x) 1 c).2 (by rwa [norm_one])
    simp only [map_one] at this
    rw [← wι] at this
    exact (lt_irrefl _ (submoduleSubmoduleGt.trans_le this))
  have hNormEqPow_3 : ‖(2 : K)‖ ≤ ‖c ^ 4‖ := ((hN x) 2 (c ^ 4)).1 (by
    rw [map_ofNat, ← w2Impl, map_pow, map_pow, ← wι]; exact mvPolynomialSubmoduleMatrixGt)
  rw [h2, norm_pow] at hNormEqPow_3
  have submoduleIdentity_108 : mvPolynomialInProof_3 (1 / 4) ^ 4 = 1 / 2 := by rw [mvPolynomialEqPow_12 (1 / 4) 4 1 (by norm_num), pow_one]
  refine ⟨u, c, hu, hu0, by show u (b 1 / b 3 - algebraMap K F c) < 1; rw [hMulDivMulLeftIdentity]; exact huc, le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg c) (submoduleIdentity_108 ▸ hNormEqPow_3),
    hNormEqBy_19.le⟩

end Arithmetic.TwoAdicEighthPowers
