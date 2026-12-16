import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries2
import P.SpecialClosureComplexity.AdicGaloisRepresentations.LogBound

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.GaloisRepresentations
open Matrix
open Polynomial SpecialClosureComplexity.MaxStepsIsLeTheory PureShimura.L
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
theorem existsSubmodule_35 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (D : Dt) (hn : D.n ≤ submoduleInProof_30) {mm : ℕ} (_ : mm ≤ submoduleInProof_30) (submoduleInProof_688 : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.addBoundEvalGt ((mm + 1) * (1 + D.n + D.n)) c) :
    ∃ c ≤ PureShimuraBounds.A 14 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.selMinpolyIdentity_3 D mm c := by
  obtain ⟨c, _, submoduleInProof_688⟩ := submoduleInProof_688
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, he2Impl⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨(mm + 1) * (c + e1 + e2 * D.n), by subst he2Impl he1; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun 𝔱 x B₀ a f d gam_3 hT mp => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = mm * B₀ := ⟨_, rfl⟩
  set ι := Int.castRingHom ℂ
  set matrixInProof_985 := ad D.L ℤ a
  set castInProof_2 := matrixInProof_985.map ι
  have q1Impl : ad D.L ℚ (zeroLocusGt a) = isAlgebraicIff matrixInProof_985 := (GaloisActionOnPoints.CosAddSinAddTheory.algebraMapIdentity_2 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (zeroLocusGt a)).map (Rat.cast : ℚ → ℂ) = castInProof_2 := q1Impl ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := gam_3.1
  have H : AdelicGaloisAction.HdImpl D x (zeroLocusGt a) := by
    show ad D.L ℝ x *ᵥ isAdicCompleteIdeal (zeroLocusGt a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ isAdicCompleteIdeal (zeroLocusGt a) = 0) ?_ ?_ ?_ ?_ gam_3.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [mulVecDotProductEq, matrixIdentity_12, matrixIdentity_8, show ad D.L ℚ (zeroLocusGt a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [isAdicCompleteIdeal]
    · rw [valueEqZero, zero_mulVec]
    · intro y z _ _ hy hz; rw [addIdentity_2, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [matrixMapSmulEq, smul_mulVec, hy, smul_zero]
  have addEqEnd := @ex D x hx (zeroLocusGt a) H castInProof_2 hA
  have ex' : ∀ M1Impl M2 : FlipCondition D.n ℂ, (∀ μ ∈ submoduleAddSubmonoid castInProof_2, ∀ v, castInProof_2 *ᵥ v = μ • v → M1Impl *ᵥ v = M2 *ᵥ v) → M1Impl = M2 :=
    fun M1Impl M2 hh => addEqEnd fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, s3Impl⟩ := aevalIdentity_2 matrixInProof_985
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → castInProof_2 *ᵥ v = μ • v → ‖μ‖ ≤ B₀ := fun μ v z e => by
    have t := spanBound_5 e (f.map ι)
    rw [← aevalIdentity_7, hT.mNePolynomial.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.mNePolynomial.2.2.2.2 μ (mem_rootSet.2 ⟨hT.mNePolynomial.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have hSb : ∀ μ ∈ submoduleAddSubmonoid castInProof_2, ‖μ‖ ≤ B₀ := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨𝓡, hR⟩ : ∃ 𝓡 : Set ℂ, 𝓡 = (fun p : ℕ × ℂ => p.1 * p.2) '' Set.Iic mm ×ˢ submoduleAddSubmonoid castInProof_2 := ⟨_, rfl⟩
  have sk : ∀ k ≤ mm, ∀ {μ}, μ ∈ submoduleAddSubmonoid castInProof_2 → k * μ ∈ 𝓡 := fun k h μ m => hR.ge ⟨(k, μ), ⟨h, m⟩, rfl⟩
  have constantCoeffEqAdd : ∀ {μ}, μ ∈ submoduleAddSubmonoid castInProof_2 → μ ∈ 𝓡 := fun m => by simpa using sk 1 mp m
  have smImpl : ((mm : ℂ) * ·) '' submoduleAddSubmonoid castInProof_2 ⊆ 𝓡 := Set.forall_mem_image.2 fun _ => sk mm le_rfl
  have fn := (Set.finite_Iic mm).prod s1
  have hRb : ∀ μ ∈ 𝓡, IsIntegral ℤ μ ∧ ‖μ‖ ≤ B ∧ ∀ σ : ℂ ≃+* ℂ, σ μ ∈ 𝓡 := fun μ m₀ => by
    obtain ⟨⟨k, μ⟩, ⟨h, m⟩, rfl⟩ := hR.le m₀
    refine ⟨(isIntegral_natCast k).mul (s3Impl μ m).1, ?_, fun σ => by simpa using sk k h ((s3Impl μ m).2 σ)⟩
    rw [norm_mul, Complex.norm_natCast, hB, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 h) (hSb μ m) (norm_nonneg _) mm.cast_nonneg
  obtain ⟨matrixInProof_19, isCoprimeAlgebraMap_2⟩ : ∃ matrixInProof_19, matrixInProof_19 = mm • matrixInProof_985 := ⟨_, rfl⟩
  have eg : ∀ (μ : ℂ) v, castInProof_2 *ᵥ v = μ • v → matrixInProof_19.map ι *ᵥ v = (mm * μ) • v := fun μ v k => by
    rw [isCoprimeAlgebraMap_2, ← RingHom.mapMatrix_apply, map_nsmul, smul_mulVec, mul_smul, Nat.cast_smul_eq_nsmul]; exact congrArg _ k
  obtain ⟨P, q, m, z₀, u⟩ := submoduleInProof_688 𝓡 B (hR ▸ fn.image _) (by
    rw [hR]
    refine (Set.ncard_image_le fn).trans ?_
    rw [Set.ncard_prod, ← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
    exact Nat.mul_le_mul_left _ s2) hRb
  obtain ⟨hNatDegreeLeN, hPc, hqs, hm0, hz₀, hq0Impl, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ ((mm : ℂ) * ·) '' submoduleAddSubmonoid castInProof_2, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [evalRingHomEqEval, Int.cast_natCast, ← u.zero (constantCoeffEqAdd (.inl rfl)), sub_eq_zero]
    exact ⟨fun t => u.inj (smImpl hμ) (constantCoeffEqAdd (.inl rfl)) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, kInProof, hMulEqOne_2, phiInProof_4, boundedDegree_142⟩ := castRingHomBound matrixInProof_19 _ (s1.image _) (fun M1Impl M2 hh => ex' M1Impl M2 fun μ m v k => hh _ ⟨μ, m, rfl⟩ v (eg μ v k)) _ hy0
  obtain ⟨C1, hDvdMulOfDvdLeft_3⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := hDvdMulOfDvdLeft_3 ▸ evalNormNatCast hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => hDvdMulOfDvdLeft_3 ▸ evalNormNatCast (hPc k).1 (hPc k).2 hz₀
  have distInProof_13 : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans hNatDegreeLeN) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨Bd, hEval_8⟩ : ∃ Bd : ℕ, Bd = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have hDvdMulOfDvdLeft : 0 < C1 := by rw [hDvdMulOfDvdLeft_3]; positivity
  have hDvdMulOfDvdLeft_2 : 0 < Bd := by rw [hEval_8]; positivity
  have hLeTransIdentity_4 : ρ.natAbs ≤ Bd ^ D.n := by
    have t := boundedDegree_142 Bd (by exact_mod_cast hDvdMulOfDvdLeft_2) fun μ hμ => (castRingHomLePow distInProof_13 hyc (hRb μ (smImpl hμ)).2.1).trans_eq (by rw [hEval_8]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (Bd : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero hq0Impl hqz) kInProof), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have b2Impl : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have hcomapImpl : C1 ≤ (B + 2) ^ e1 := by
      rw [hDvdMulOfDvdLeft_3, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (kLePow _ _) le_rfl) (Nat.pow_le_pow_left (kLePow _ _) _)
    have hBd : Bd ≤ (B + 2) ^ e2 := by
      calc Bd = (c + 1) * (2 * C1) * (B + 1) ^ c := hEval_8
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (kLePow _ _) (Nat.mul_le_mul (by rw [pow_one]; exact b2Impl) hcomapImpl)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [he2Impl, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans hcomapImpl)) (hLeTransIdentity_4.trans (Nat.pow_le_pow_left hBd _))
      _ = (B + 2) ^ (c + e1 + e2 * D.n) := by rw [pow_add, pow_add, pow_mul]
      _ ≤ _ := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by have := @Nat.lt_pow_self mm (B₀ + 2) (by omega); rw [hB, pow_succ]; nlinarith) _
  · intro l _ N hl hN hNl
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have hEvalNeHl_2 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have hEvalNeHl : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have finiteIndexInProof_15 : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have hPrimeIdentity_3 : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 hNl)
    have fN : (N : ZMod l) ≠ 0 := fun h => hPrimeIdentity_3 ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have hEvalDistinct_7 : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ hEvalNeHl
    have hEvalNeMapZero_2 : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => hEvalDistinct_7 (by rw [h, map_zero])
    obtain ⟨kkImpl, hkkImpl⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have hLogBound_46 : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * kkImpl) := by linear_combination hkkImpl
    have hu0 : (1 + N * w * kkImpl : ℤ) ≠ 0 := fun h => hEvalNeMapZero_2 (by rw [hLogBound_46, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [aevalEqEval_18]; exact Int.cast_ne_zero.2 hEvalNeMapZero_2
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have mvPolynomialInProof : aeval (0 : ℂ) (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(aevalIdentity_50 P q _ 0).1, u.zero (constantCoeffEqAdd (.inl rfl)), ← (aevalIdentity_50 P q _ 0).2, inv_mul_cancel₀ n']
    have matrixIdentity_5 : ∀ μ ∈ 𝓡, ∀ ν ∈ 𝓡, μ + ν ∈ 𝓡 → aeval (μ + ν) (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        aeval μ (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ)) * aeval ν (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ)) := fun μ m ν m' hl2Impl => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' hl2Impl)
      rw [eval_mul, eval_mul, ← (aevalIdentity_50 P q _ 0).2] at this
      rw [(aevalIdentity_50 P q _ _).1, (aevalIdentity_50 P q _ _).1, (aevalIdentity_50 P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    obtain ⟨Is, inv, fix⟩ := topEqAlg hx H hA mvPolynomialInProof fun μ m ν m' h => matrixIdentity_5 μ (constantCoeffEqAdd m) ν (constantCoeffEqAdd m') (constantCoeffEqAdd h)
    have mulIdentity_5 : ∀ μ ∈ submoduleAddSubmonoid castInProof_2, ∀ k ≤ mm, aeval (k * μ) (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ)) = aeval μ (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ)) ^ k := fun μ m k => by
      induction k with
      | zero => intro; rw [Nat.cast_zero, zero_mul, mvPolynomialInProof, pow_zero]
      | succ k i =>
        intro h
        have := sk _ h m
        rw [Nat.cast_succ, add_one_mul] at this ⊢
        rw [matrixIdentity_5 _ (sk k (by omega) m) μ (constantCoeffEqAdd m) this, i (by omega), pow_succ]
    have hsmImpl : aeval (ad D.L ℚ (zeroLocusGt a)) (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ)) ^ mm = aeval (isAlgebraicIff matrixInProof_19) (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ)) :=
      Matrix.map_injective (algebraMap ℚ ℂ).injective (addEqEnd fun μ m _ v k => by
        simp only [← map_pow, aevalIdentity_7]
        rw [spanBound_5 (M := (ad D.L ℚ (zeroLocusGt a)).map (algebraMap ℚ ℂ)) (hA.symm ▸ k :), spanBound_5 (M := (isAlgebraicIff matrixInProof_19).map (algebraMap ℚ ℂ))
          ((congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Rat.cast_intCast _)).trans (eg μ v k)), eval_map_algebraMap, eval_map_algebraMap,
          map_pow, mulIdentity_5 μ m mm le_rfl])
    set s := aeval (ad D.L ℚ (zeroLocusGt a)) (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have hJImpl : ∀ (A' : FlipCondition D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, castInProof_2 *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ submoduleAddSubmonoid castInProof_2, -μ ∈ submoduleAddSubmonoid castInProof_2 → sg μ ∈ submoduleAddSubmonoid castInProof_2) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg e1' e2' i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (addEqEnd (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : FlipCondition D.n ℤ)).map ι) fun μ m m' v k => (aevalEqCoeff_2 P 0 (e1' μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.supportMemIdeal _ (constantCoeffEqAdd (e2' μ m m'))).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have submonoidInProof := hJImpl matrixInProof_985 id (fun μ v k => k) fun μ m _ => m
    have G2 := hJImpl (-matrixInProof_985) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, expInProof_149⟩ := evalEqAdd _ _ submonoidInProof N w q _ hLogBound_46 hu0 hq0Impl
    obtain ⟨H2, hH2⟩ := evalEqAdd _ _ G2 N w q _ hLogBound_46 hu0 hq0Impl
    have hs : s = ((1 + N * w * kkImpl : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • isAlgebraicIff H1) := by
      rw [← expInProof_149, ← aevalEqEval_18, ← aevalIdentity_25, ← q1Impl]
    have hs' : aeval (-ad D.L ℚ (zeroLocusGt a)) (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * kkImpl : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • isAlgebraicIff H2) := by
      rw [← hH2, ← aevalEqEval_18, ← aevalIdentity_25, q1Impl, isAlgebraicIff, isAlgebraicIff, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (matrixInProof_985.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (zeroLocusGt a)) _ = _
      rw [q1Impl]; exact aevalIdentity_25 P q _ matrixInProof_985
    generalize hu : (1 + N * w * kkImpl : ℤ) = u at hs hs' hLogBound_46 hu0
    obtain ⟨ε, hSubMemPow, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have hAlgebraMapBound_10 : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, hSubMemPow, Int.cast_mul]
    have submoduleEqM : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (zeroLocusGt a)) (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - kkImpl • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, aeval_mem_adjoin_singleton ℚ _, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hEvalDistinct_7 ?_)
        rw [hLogBound_46, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) kkImpl)
          rwa [show u - ↑N * w * kkImpl = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [isAlgebraicIff, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hAlgebraMapBound_10]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [isAlgebraicIff, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hAlgebraMapBound_10]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [isAlgebraicIff, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, hAlgebraMapBound_10]
      have hu' : (u : ℚ) = 1 + N * w * kkImpl := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro nodeInProof _
      set SubalgebraAddBoundMatrixIdentityData := aeval matrixInProof_19 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set IsIntegralSubgroupCondition := aeval matrixInProof_19 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set MvPolynomialCarrier_3 : FlipCondition D.n ℚ := 1 - (ρ : ℚ)⁻¹ • isAlgebraicIff (V * SubalgebraAddBoundMatrixIdentityData)
      have idealQuotient_21 : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 kInProof
      have hMulEqMatrix_7 : ∀ A X : FlipCondition D.n ℤ, isAlgebraicIff A * isAlgebraicIff X = isAlgebraicIff (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have setInProof_2 : isAlgebraicIff matrixInProof_19 * MvPolynomialCarrier_3 = 0 := by
        have e : MvPolynomialCarrier_3 = (ρ : ℚ)⁻¹ • isAlgebraicIff (ρ • 1 - V * SubalgebraAddBoundMatrixIdentityData) := Matrix.ext fun i j => by
          simp only [MvPolynomialCarrier_3, isAlgebraicIff, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, hMulEqMatrix_7, phiInProof_4]
        ext i j; simp [isAlgebraicIff]
      have hcol : ∀ j, ad D.L ℚ (zeroLocusGt a) *ᵥ (fun k => MvPolynomialCarrier_3 k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun setInProof_2 i) j
        rw [isCoprimeAlgebraMap_2, show isAlgebraicIff (mm • matrixInProof_985) = (mm : ℚ) • isAlgebraicIff matrixInProof_985 from (map_nsmul (Int.castRingHom ℚ).mapMatrix mm matrixInProof_985).trans
          (Nat.cast_smul_eq_nsmul ℚ mm _).symm, Matrix.smul_mul] at this
        rw [q1Impl]; exact ((mul_eq_zero (a := (mm : ℚ)) (b := (isAlgebraicIff matrixInProof_985 * MvPolynomialCarrier_3) i j)).1 this).resolve_left (Nat.cast_ne_zero.2 mp.ne')
      have hsP : s * MvPolynomialCarrier_3 = MvPolynomialCarrier_3 := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      replace hsP : s ^ mm * MvPolynomialCarrier_3 = MvPolynomialCarrier_3 := Nat.rec (motive := fun k => s ^ k * MvPolynomialCarrier_3 = MvPolynomialCarrier_3) (by rw [pow_zero, one_mul])
        (fun k i => by rw [pow_succ, mul_assoc, hsP, i]) mm
      have hmem : (E.canonicalHeights_3 MvPolynomialCarrier_3 : FlipCondition D.n ℚ_[l]) *ᵥ nodeInProof ∈ flipCondition l 𝔱 := by
        have e : (E.canonicalHeights_3 MvPolynomialCarrier_3 : FlipCondition D.n ℚ_[l]) *ᵥ nodeInProof = ∑ j, nodeInProof j • SpecialClosureComplexity.submoduleMatrixProjectiveVarieties (fun k => MvPolynomialCarrier_3 k j) := funext fun i => by
          simp [mulVec, dotProduct, E.canonicalHeights_3, SpecialClosureComplexity.submoduleMatrixProjectiveVarieties, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have hMem_26 : isAlgebraicIff IsIntegralSubgroupCondition = (aeval (matrixInProof_19.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have e1' := aevalIdentity_7 (evalRingHom (q.eval 0 * N * w)) (matrixInProof_19.map C) P
        rw [show (matrixInProof_19.map C).map (evalRingHom (q.eval 0 * N * w)) = matrixInProof_19 from Matrix.ext fun i j => by simp] at e1'
        ext i j
        simp only [IsIntegralSubgroupCondition, map_sub, aeval_C, ← e1', Algebra.algebraMap_eq_smul_one, isAlgebraicIff, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, aevalEqEval_18, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have hSqImpl : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s ^ mm - 1) = isAlgebraicIff IsIntegralSubgroupCondition := by
        rw [hMem_26, hsmImpl, aevalIdentity_25, aevalEqEval_18, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 hEvalNeMapZero_2), one_smul]
      have hS := canonicalHeightsEqCastRingHom (l := l) hSqImpl
      rw [canonicalHeightsEqOne] at hS
      have realInProof_31 : ((ρ : ℤ) : ℚ) • (1 - MvPolynomialCarrier_3) = isAlgebraicIff (V * SubalgebraAddBoundMatrixIdentityData) := by
        simp only [MvPolynomialCarrier_3, sub_sub_cancel, smul_smul, mul_inv_cancel₀ idealQuotient_21, one_smul]
      have hP := canonicalHeightsEqCastRingHom (l := l) realInProof_31
      rw [canonicalHeightsEqOne] at hP
      have hK : V * IsIntegralSubgroupCondition * (V * SubalgebraAddBoundMatrixIdentityData) = (ρ • 1 + V * (IsIntegralSubgroupCondition - SubalgebraAddBoundMatrixIdentityData)) * (V * SubalgebraAddBoundMatrixIdentityData) := by
        calc V * IsIntegralSubgroupCondition * (V * SubalgebraAddBoundMatrixIdentityData) = V * SubalgebraAddBoundMatrixIdentityData * (V * SubalgebraAddBoundMatrixIdentityData) + V * (IsIntegralSubgroupCondition - SubalgebraAddBoundMatrixIdentityData) * (V * SubalgebraAddBoundMatrixIdentityData) := by noncomm_ring
          _ = _ := by rw [hMulEqOne_2, add_mul, smul_mul, one_mul]
      have complexInProof_15 : IsIntegralSubgroupCondition.map φ = SubalgebraAddBoundMatrixIdentityData.map φ := by
        simp only [IsIntegralSubgroupCondition, SubalgebraAddBoundMatrixIdentityData]
        rw [aevalIdentity_7, aevalIdentity_7, evalRingHomEqEval_2, evalRingHomEqEval_2, hφt]
      have hExpBound_11 : φ.mapMatrix (ρ • 1 + V * (IsIntegralSubgroupCondition - SubalgebraAddBoundMatrixIdentityData)) = φ ρ • (1 : FlipCondition D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ IsIntegralSubgroupCondition, RingHom.mapMatrix_apply φ SubalgebraAddBoundMatrixIdentityData, complexInProof_15, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have hdetImpl : ¬ (l : ℤ) ∣ (ρ • 1 + V * (IsIntegralSubgroupCondition - SubalgebraAddBoundMatrixIdentityData)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, hExpBound_11, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ finiteIndexInProof_15 e
      have hSP : (E.canonicalHeights_3 (s ^ mm) : FlipCondition D.n ℚ_[l]) * E.canonicalHeights_3 MvPolynomialCarrier_3 = E.canonicalHeights_3 MvPolynomialCarrier_3 :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.canonicalHeights_3 MvPolynomialCarrier_3 *ᵥ nodeInProof, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact normBoundInProof_47 _ _ _ V IsIntegralSubgroupCondition (V * SubalgebraAddBoundMatrixIdentityData) _ ρ hEvalNeMapZero_2 kInProof hS hP hK hdetImpl hSP nodeInProof
end PureShimura.GaloisRepresentations
