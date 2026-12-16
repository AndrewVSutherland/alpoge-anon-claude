import P.SiegelThetaBounds.ThetaCharacteristics.SubgroupEquiv
import P.IntegralShimuraModels.HeckeFrobenius.IsAlgebraic

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory
open Matrix Complex SiegelModularVarieties.colIdentityMemValuationSubring
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas

theorem valuationBoundEvalIff (uniformPoints_3 : SubringSpanBoundCondition) (aevalIff_3 : LieSubmonoidCondition) (aut : F.SubfieldCountableCondition) (sys : MatrixSubmoduleCondition_2) : SubringLieCondition_3 := by
  rintro g M lv c₀ τ k 𝔥 N₀ v l a₁ O z π ⟨hτ, fd, valuationBoundEvalIff_3, rk⟩ n0 a p lp lt v1 hMapNatCastIff hAlgebraMapNeZero_2 hValuationLtOne_5 valuationBound evalIff_4 la
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have : NumberField k := ⟨⟩
  have analyticAtInProof := lp.pos
  have : NeZero l := ⟨analyticAtInProof.ne'⟩
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 d; omega)
  obtain ⟨S, H⟩ := matrixSubgroup sys analyticAtInProof hτ n0
  rw [← Nat.cast_mul] at v1
  have polynomialMvPolynomial_3 := valuationEqOne_68 O (Dvd.intro_left M rfl) v1
  have v2 : O.valuation 2 = 1 := valuationEqOne_68 O (a := 2) ((Dvd.dvd.trans (by norm_num) d).mul_right l) v1
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π analyticAtInProof
  have t0 : t ≠ 0 := by rintro rfl; exact hAlgebraMapNeZero_2 (zero_pow analyticAtInProof.ne')
  have ta := (hPowIdentity_8.isAlgebraicInProof k hMapNatCastIff).of_pow analyticAtInProof
  obtain ⟨q, q0, subIffIdeal⟩ := hPowIdentity_8.pNeValuation O (hPowIdentity_8.isAlgebraicInProof k hMapNatCastIff) hAlgebraMapNeZero_2 hValuationLtOne_5
  rw [map_pow] at hValuationLtOne_5 valuationBound evalIff_4
  have wittVector_6 : O.valuation t < 1 := (pow_lt_one_iff_of_nonneg zero_le' analyticAtInProof.ne').1 hValuationLtOne_5
  obtain ⟨σ, fx, valuationLtOne_6, ne⟩ := hPowIdentity_8.existsMvPolynomialTotalDegree k (hPowIdentity_8.invMemNonunitsIff aut) O q0 subIffIdeal ta fun b hb e =>
    (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 t0)) wittVector_6 lp.one_lt).not_ge (e ▸ valuationBound b hb (e ▸ wittVector_6))
  have pr := isPrimitiveRoot analyticAtInProof
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ t / t) (by
    rw [div_pow, ← map_pow, fx _ hMapNatCastIff, div_self hAlgebraMapNeZero_2])
  have hi1 : ex (1 / l) ^ i ≠ 1 := fun e => ne ((div_eq_one_iff_eq t0).1 (hi ▸ e))
  obtain ⟨u, mk, isUnitComap, κ, hκ⟩ := uniformPoints_3 g M lv σ c₀ τ hτ τ hτ n0 (fx _ valuationBoundEvalIff_3) fun c => fx _ (rk c₀ c)
  have lieInProof_7 : 0 < 32 * l ^ 2 := by positivity
  have hIsCoprimeEqPowRight : CoreCondition 32 (u 32) 1 := by
    have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
    exact coreCondition_3 (mk.zModIdentity _ _ (by omega) this) (coreCondition this isUnitComap)
  have cm := subgroupEquiv_18 (mk.zModIdentity (2 * l * l) _ lieInProof_7 ⟨16, by ring⟩) (aevalIff_3 g σ τ u 𝔥 N₀ v mk
    (.inl (coreCondition_3 (mk.zModIdentity 4 32 (by norm_num) (by norm_num)) (coreCondition (by norm_num) hIsCoprimeEqPowRight))) a p _ (by positivity))
  replace hIsCoprimeEqPowRight := coreCondition_3 (coreCondition_4 (mk.zModIdentity _ _ lieInProof_7 (Dvd.intro _ rfl))) hIsCoprimeEqPowRight
  have subIsSymm : IsSymmSubCondition (32 * l ^ 2) (u (32 * l ^ 2)) := by
    obtain ⟨m, h1, h2⟩ := mk.mul _ lieInProof_7
    have p1 := isPrimitiveRoot lieInProof_7
    rw [zIdentity_26 valuationLtOne_6 (by
      rw [show ((32 * l ^ 2 : ℕ) : ℂ) = 2 ^ 5 * l ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, polynomialMvPolynomial_3]
      simp) p1.pow_eq_one, div_eq_mul_one_div (m : ℂ), hPowIdentity_8.mulEqPow] at h1
    obtain ⟨c, hc⟩ := (p1.zpow_eq_one_iff_dvd (m - 1)).1 (by
      rw [zpow_sub_one₀ (valueNeZero _), ← h1, mul_inv_cancel₀ (valueNeZero _)])
    exact coreCondition_3 h2 (hPowIdentity_8.matrixIff.2 ⟨c • J (Fin g) ℤ, by rw [smul_smul, ← hc, sub_smul, one_smul]; abel⟩)
  replace hκ := hκ l _ lieInProof_7 dvd_rfl
  generalize u (32 * l ^ 2) = h at *
  obtain ⟨h', -, i2Impl⟩ := mulIdentity_535 (K := l) (coreCondition ⟨32 * l, by ring⟩ subIsSymm)
  obtain ⟨m, lm, hm⟩ := powEqOne_9 lp (by simp; omega) (IsUnit.of_mul_eq_one _ i2Impl)
  obtain ⟨N, hN⟩ := hPowIdentity_8.matrixIff.1 (hPowIdentity_8.isCoprimePowRight lo (A := h ^ (m * l * (8 * M ^ 2)))
    (by rw [matrixIff] at hIsCoprimeEqPowRight ⊢; rw [map_pow, hIsCoprimeEqPowRight, map_one, one_pow]) (coreCondition_2 _ _)
    (by rw [matrixIff, map_pow, pow_mul, hm, one_pow, map_one]))
  have matrixInProof_52 : h ^ (m * l * (8 * M ^ 2)) = 1 + (2 * l : ℤ) • (16 : ℤ) • N := by rw [hN]; push_cast; module
  have subalgebraInProof_77 : IsSymmSubCondition (2 * l * l) h := coreCondition ⟨16, by ring⟩ subIsSymm
  have it : ∀ n x, σ^[n] (detNeAlgebraMap l c₀ τ x) = (ex (1 / (8 * M ^ 2)) ^ κ) ^ n * detNeAlgebraMap l c₀ τ (h ^ n *ᵥ x) := fun n x => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_pow, fx _ valuationBoundEvalIff_3, hκ, mulVec_mulVec, ← pow_succ',
        ← mul_assoc, ← pow_succ]
  have z1Impl : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    exact_mod_cast (isPrimitiveRoot (show 0 < 8 * M ^ 2 by positivity)).pow_eq_one
  refine ⟨(16 : ℤ) • N, (i * (m * (8 * M ^ 2)) * a₁ : ℕ), fun e => ?_,
    idealInProof_41 analyticAtInProof (matrixInProof_52 ▸ succPowSucc_8 subalgebraInProof_77 _) (matrixInProof_52 ▸ subgroupEquiv_22 subalgebraInProof_77 cm _), fun b η D j ⟨D0Impl, hvImpl⟩ => ?_⟩
  · have valueEqZero_22 : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd M0 e; omega
    have argumentInProof_5 : ¬ l ∣ 8 := fun e => valueEqZero_22 (e.trans (Dvd.dvd.trans (by norm_num) lv.1))
    exact lp.not_dvd_mul (lp.not_dvd_mul   (fun e => hi1 ((pr.pow_eq_one_iff_dvd i).2 e))
      (lp.not_dvd_mul lm (lp.not_dvd_mul   argumentInProof_5 fun e => valueEqZero_22 (lp.dvd_of_dvd_pow e)))) la (Int.natCast_dvd_natCast.1 e)
  · rw [evalIff_4, ← pow_mul, ← pow_mul] at hvImpl
    obtain ⟨c, s, hs, e⟩ := powDvdIdeal (q := aevalIdentity_2 (((16 : ℤ) • N) *ᵥ b) b) (n := m * l * (8 * M ^ 2)) valuationLtOne_6 lp polynomialMvPolynomial_3 t0 ta
      (isAlgebraicInProof_46 M0 d analyticAtInProof S (fun c => hPowIdentity_8.isAlgebraicInProof k (rk c₀ c)) _) pr.pow_eq_one hi1
      (by rw [hi, div_mul_cancel₀ _ t0]) (by
        have e1 : ∀ x, h ^ (m * l * (8 * M ^ 2)) *ᵥ x = x + (4 * (2 * l) : ℤ) • (4 : ℤ) • N *ᵥ x := fun x => by
          rw [matrixInProof_52, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec]; module
        rw [it, pow_right_comm, pow_mul', z1Impl, one_pow, one_pow, one_mul, e1, hPowIdentity_8.matrixIdentity_160 S, ← hPowIdentity_8.matrixEqPow_13 analyticAtInProof.ne']
        congr 1
        refine hPowIdentity_8.mulOneMatrixIdentityEq S (8 * aevalIdentity_2 (N *ᵥ b) η + 8 * aevalIdentity_2 (N *ᵥ η) b + 4 * l * aevalIdentity_2 (N *ᵥ η) η) ?_
        simp only [smul_mulVec, mulVec_add, mulVec_smul, hPowIdentity_8.aevalIdentityIdentity_12, hPowIdentity_8.aevalIdentityIdentity_10, hPowIdentity_8.aevalIdentityIdentity_9, hPowIdentity_8.aevalIdentityIdentity_13]
        ring) D0Impl hvImpl
    exact ⟨c, s, hs, by rw [← e]; push_cast; ring⟩

end SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory
