import P.DiophantineApplications.WronskianRatioBounds.BinaryPolynomial2
import P.DiophantineApplications.TwoAdicResidueFields.SeventhPowerLevelAndCompletion

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem xEqY_103 {κ : Type} [Field κ] (two : (2 : κ) = 0) {x y : κ} (e : x ^ 8 = y ^ 8) : x = y :=
  sub_eq_zero.1 (pow_eq_zero_iff (by norm_num : 8 ≠ 0) |>.1 (by c2 two, e))
theorem maxBound_29 {F : Type} [Field F] {w : Valuation F Γ} {c : Fin 4 → F} (h : ¬ FourTermEighthPowers.firstPairValuationRatio w c < 1) (i : Fin 4) :
    w (c i) ≤ max (w (c 0)) (w (c 1)) := by
  refine le_of_not_gt fun b => h ?_
  have b' := b.trans_le (leSupMemUnivLe_2 w c i)
  exact (div_lt_one₀ (zero_le'.trans_lt b')).2 b'

theorem mvPolynomialHaveI_2 (p1 : binaryPolynomialBinaryPolynomial_4.colIdentityMemValuationSubring) (p2 : binaryPolynomialBinaryPolynomial_4.BinaryPolynomialImpl) (hg : binaryPolynomialBinaryPolynomial_4.ValuationCondition) : binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist_4 := by
  rintro K F _ _ _ _ _ _ D S a ζ X mvPolynomialInProof polynomialMvPolynomial h2 hζ hs - hN hd hO hk t3Impl t0 tendstoGtCoeff s0 sd ⟨w, hw, he⟩
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hPowIdentity_39 : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have toNNRealSubmodule := hs.ne 3
  have q3Impl : ∀ v : Valuation F Γ, 0 < v (a 3) := fun v => zero_lt_iff.2 (v.ne_zero_iff.2 toNNRealSubmodule)
  have cardLeM : ∀ {c : K}, ‖c‖ ≤ 1 → S.finsuppStrictBound (algebraMap K F c) ≤ 1 := fun {c} h => by
    simpa using (hN c 1).2 (by simpa using h)
  have hAlgebraMapIffNorm : ∀ {c : K}, S.finsuppStrictBound (algebraMap K F c) < 1 ↔ ‖c‖ < 1 := fun {c} => by
    rw [← not_le, ← not_le, not_iff_not]; simpa using hN 1 c
  have t1 : S.finsuppStrictBound (a 1 / a 3) = 1 := he.eq_one_iff_eq_one.2 (oneIdentity_91 hw)
  have signIdentity : ∀ c : K, ¬ S.finsuppStrictBound (a 1 / a 3 - algebraMap K F c) < 1 := fun c b => by
    have := hw.2 (Polynomial.X - Polynomial.C c)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    refine (he.lt_one_iff_lt_one.1 b).not_ge ?_
    rw [this]
    refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
    simp
  obtain ⟨d, hd0Impl⟩ : ∃ d, S.w d (a 1 / a 3) < 1 := by
    by_contra b
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3)⁻¹ fun d => by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt fun z => b ⟨d, z⟩)
    have c1 : S.finsuppStrictBound (algebraMap K F c) = 1 := by
      rw [Valuation.map_sub_swap] at hc
      rw [S.finsuppStrictBound.map_eq_of_sub_lt (by rwa [map_inv₀, t1, inv_one]), map_inv₀, t1, inv_one]
    have c0 : algebraMap K F c ≠ 0 := fun z => by simp [z] at c1
    have b0Impl := div_ne_zero (hs.ne 1) toNNRealSubmodule
    refine signIdentity c⁻¹ ?_
    rw [map_inv₀, show a 1 / a 3 - (algebraMap K F c)⁻¹ =
      -(((a 1 / a 3)⁻¹ - algebraMap K F c) * (a 1 / a 3) * (algebraMap K F c)⁻¹) by
        generalize a 1 / a 3 = t at b0Impl; field_simp; ring,
      Valuation.map_neg, map_mul, map_mul, t1, map_inv₀ S.finsuppStrictBound, c1, inv_one, mul_one, mul_one]
    exact hc
  obtain ⟨u0, primrecGtUnpair⟩ : S.w d (a 0) = S.w d (a 3) ∧ S.w d (a 2) = S.w d (a 3) := by
    have notBallCountable := (p1 K F D _ _ a _ X (oneStrictBound_2 S d normBoundInProof_5) hPowIdentity_39 hs (hO d)).1
    have wz : S.w d (algebraMap K F ζ) = 1 := (pow_eq_one_iff_of_nonneg zero_le' (by norm_num : 8 ≠ 0)).1 (by
      rw [← map_pow, hPowIdentity_39, Valuation.map_neg, map_one])
    rw [map_div₀, div_lt_one₀ (q3Impl _)] at hd0Impl
    have b1Impl : S.w d (a 3) ≤ max (S.w d (a 0)) (S.w d (a 1)) := maxBound_29 (notBallCountable (0, false)) 3
    have b2Impl : S.w d (a 0) ≤ max (S.w d (a 1)) (S.w d (a 3)) := maxBound_29 (notBallCountable (1, true)) 2
    have b3Impl : S.w d (a 2) ≤ max (S.w d (a 1)) (S.w d (a 3)) := maxBound_29 (notBallCountable (1, true)) 3
    have b4Impl : S.w d (algebraMap K F ζ * a 3) ≤ max (S.w d (a 2)) (S.w d (algebraMap K F ζ * a 1)) :=
      maxBound_29 (notBallCountable (2, true)) 3
    rw [map_mul, map_mul, wz, one_mul, one_mul] at b4Impl
    rw [max_eq_right hd0Impl.le] at b2Impl b3Impl
    exact ⟨le_antisymm b2Impl ((le_max_iff.1 b1Impl).resolve_right hd0Impl.not_ge),
      le_antisymm b3Impl ((le_max_iff.1 b4Impl).resolve_right hd0Impl.not_ge)⟩
  have evalElimGt : ∀ i, S.finsuppStrictBound (a i) = S.finsuppStrictBound (a 3) := fun i => by
    fin_cases i
    · exact le_antisymm (lamLeB S d u0.le) (lamLeB S d u0.ge)
    · rwa [map_div₀, div_eq_one_iff_eq (q3Impl _).ne'] at t1
    · exact le_antisymm (lamLeB S d primrecGtUnpair.le) (lamLeB S d primrecGtUnpair.ge)
    · rfl
  have top : ∀ v : Valuation F Γ, (∀ i, v (a i) = v (a 3)) → ∀ i, v (a i) = maxCoordinateValuation v a := fun v h i => by
    obtain ⟨j, hj⟩ := existsExistsMemEqSupUniv v a
    rw [← hj, h, h j]
  have all := top _ evalElimGt
  have one : ∀ i, S.finsuppStrictBound (a i / a 3) = 1 := fun i => by rw [map_div₀, evalElimGt, div_self (q3Impl _).ne']
  have nd : ∀ i j, ‖polynomialMvPolynomial j - polynomialMvPolynomial i‖ ≤ max ‖polynomialMvPolynomial j‖ ‖polynomialMvPolynomial i‖ := fun i j => by
    rw [sub_eq_add_neg, ← norm_neg (polynomialMvPolynomial i)]; exact IsUltrametricDist.norm_add_le_max _ _
  obtain ⟨hAlgebraMapDistinct_12, factorialBound⟩ : algebraMap K F mvPolynomialInProof ≠ 0 ∧ ¬ (‖polynomialMvPolynomial 1‖ < 1 ∧ ‖polynomialMvPolynomial 2‖ < 1) := by
    obtain ⟨e, heImpl⟩ := hg K F D S (Finset.univ.image a) (by simpa using hs.ne) hd
    have cmp : ∀ {g : F}, primrecSucc (S.w e g) = 0 → S.w e g = S.finsuppStrictBound g := fun {g} h => by
      rcases eq_or_ne g 0 with rfl | g0Impl
      · simp
      · have b1Impl := (S.w e).ne_zero_iff.2 g0Impl
        have b2Impl := S.finsuppStrictBound.ne_zero_iff.2 g0Impl
        exact le_antisymm ((multiplicativeIff b1Impl b2Impl).2 (Or.inr ⟨S.size _ _, by rw [h, S.hPrimrecSuccEqZero]⟩))
          ((multiplicativeIff b2Impl b1Impl).2 (Or.inr ⟨(S.size _ _).symm, by rw [h, S.hPrimrecSuccEqZero]⟩))
    have al := top (S.w e) fun i => by rw [cmp (heImpl _ (by simp)), cmp (heImpl (a 3) (by simp)), evalElimGt]
    have b1Impl := (p2 K F D _ _ a _ X (oneStrictBound_2 S e normBoundInProof_5) hPowIdentity_39 hs (hO e) al).2.1
    rw [← hk, ← cmp (S.const e mvPolynomialInProof), pow_left_inj₀ zero_le' zero_le' two_ne_zero, maxWronskianRatio,
      div_eq_iff (pow_ne_zero 2 (al 3 ▸ (q3Impl _).ne'))] at b1Impl
    obtain ⟨⟨i, j⟩, -, b2Impl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun q : Fin 4 × Fin 4 => S.w e (coordinateWronskian D a q.1 q.2)
    have hAlgebraMapDistinct_12 : algebraMap K F mvPolynomialInProof ≠ 0 := fun z => by
      have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w e (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (0, 1))
      rw [b1Impl, z, map_zero, zero_mul] at this
      exact hs.atTopAlgebraMap 0 1 (by decide) ((S.w e).zero_iff.1 (le_antisymm this zero_le'))
    refine ⟨hAlgebraMapDistinct_12, fun ⟨c1, c3Impl⟩ => ?_⟩
    have smImpl : ∀ i, ‖polynomialMvPolynomial i‖ < 1 := fun i => by
      fin_cases i
      · exact (congrArg norm t0).trans_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt c1 c3Impl))
      · exact c1
      · exact c3Impl
      · exact (congrArg norm t3Impl).trans_lt (by simp)
    have b3Impl := (S.w e).map_add_lt (sd e i j (al i) (al j))
      (oneStrictBound_2 S e (hAlgebraMapIffNorm.2 ((nd i j).trans_lt (max_lt (smImpl j) (smImpl i)))))
    rw [sub_add_cancel, la, map_div₀, map_div₀, map_mul, al i, al j, ← pow_two, ← b2Impl, b1Impl,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (al 3 ▸ (q3Impl _).ne')), div_self ((S.w e).ne_zero_iff.2 hAlgebraMapDistinct_12)] at b3Impl
    exact b3Impl.false
  have powBoundInProof_181 : ∀ i j, S.finsuppStrictBound (la D a i j / algebraMap K F mvPolynomialInProof) ≤ 1 := fun i j => by
    have := S.finsuppStrictBound.map_add_le (s0 i j (all i) (all j)).le (cardLeM ((nd i j).trans (max_le (tendstoGtCoeff j) (tendstoGtCoeff i))))
    rwa [sub_add_cancel] at this
  let ρ := IsLocalRing.residue S.finsuppStrictBound.valuationSubring
  have hz : ∀ y : S.finsuppStrictBound.valuationSubring, ρ y = 0 ↔ S.finsuppStrictBound y < 1 := fun y => by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  have two : (2 : IsLocalRing.ResidueField S.finsuppStrictBound.valuationSubring) = 0 := (map_ofNat ρ 2).symm.trans ((hz 2).2 normBoundInProof_5)
  let Y : Fin 4 → S.finsuppStrictBound.valuationSubring := fun i => ⟨a i / a 3, (one i).le⟩
  let L : Fin 4 → S.finsuppStrictBound.valuationSubring := fun i => ⟨la D a 3 i / algebraMap K F mvPolynomialInProof, powBoundInProof_181 3 i⟩
  let Θ : Fin 4 → S.finsuppStrictBound.valuationSubring := fun i => ⟨algebraMap K F (polynomialMvPolynomial i), cardLeM (tendstoGtCoeff i)⟩
  have r1 : ∀ i, ρ (L i) = ρ (Θ i) := fun i => by
    have := s0 3 i (all 3) (all i)
    rw [t3Impl, sub_zero] at this
    exact sub_eq_zero.1 ((map_sub ρ _ _).symm.trans ((hz _).2 this))
  have r2 := congrArg ρ (show Θ 0 = Θ 1 + Θ 2 from Subtype.ext ((congrArg (algebraMap K F) t0).trans
    (map_add (algebraMap K F) _ _)))
  have addBound := congrArg ρ (show Y 0 ^ 8 + 1 = Y 1 ^ 8 + Y 2 ^ 8 from Subtype.ext (by
    show (a 0 / a 3) ^ 8 + 1 = (a 1 / a 3) ^ 8 + (a 2 / a 3) ^ 8
    field_simp
    exact hs.eq))
  have zMod_4 := congrArg ρ (show Y 0 ^ 8 * L 0 = Y 1 ^ 8 * L 1 + Y 2 ^ 8 * L 2 from Subtype.ext (by
    show (a 0 / a 3) ^ 8 * (la D a 3 0 / _) = (a 1 / a 3) ^ 8 * (la D a 3 1 / _) + (a 2 / a 3) ^ 8 * (la D a 3 2 / _)
    have h := congrArg D hs.eq
    have := hs.ne 0; have := hs.ne 1; have := hs.ne 2
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one] at h
    simp only [la, coordinateWronskian]
    field_simp
    linear_combination (a 3 / 8) * h - D (a 3) * hs.eq))
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at r2 addBound zMod_4
  rw [r1, r1, r1, r2] at zMod_4
  have hboundaryEq : ρ (Θ 1) * (ρ (Y 0) - ρ (Y 1)) ^ 8 = ρ (Θ 2) * (1 + ρ (Y 1)) ^ 8 := by c2 two, zMod_4 + ρ (Θ 2) * addBound
  have hideal : ρ (Y 2) - 1 = ρ (Y 0) - ρ (Y 1) := xEqY_103 two (by c2 two, addBound)
  have baseInProof_2 : ρ (Θ 1) ≠ 0 := fun z => by
    rw [z, zero_mul] at hboundaryEq
    rcases mul_eq_zero.1 hboundaryEq.symm with b | b
    · exact factorialBound ⟨hAlgebraMapIffNorm.1 ((hz _).1 z), hAlgebraMapIffNorm.1 ((hz _).1 b)⟩
    · refine signIdentity 1 ?_
      rw [map_one]
      exact (hz (Y 1 - 1)).1 (by
        rw [map_sub, map_one]; c2 two, (pow_eq_zero_iff (by norm_num : 8 ≠ 0) |>.1 b))
  have n1 : ‖polynomialMvPolynomial 1‖ = 1 := le_antisymm (tendstoGtCoeff 1) (le_of_not_gt fun b => baseInProof_2 ((hz _).2 (hAlgebraMapIffNorm.2 b)))
  have w1Impl : S.finsuppStrictBound (algebraMap K F (polynomialMvPolynomial 1)) = 1 := le_antisymm (cardLeM n1.le) (le_of_not_gt fun b => (hAlgebraMapIffNorm.1 b).ne n1)
  have h10Impl : polynomialMvPolynomial 1 ≠ 0 := fun z => by simp [z] at n1
  have h1Impl : algebraMap K F (polynomialMvPolynomial 1) ≠ 0 := (map_ne_zero _).2 h10Impl
  refine ⟨n1, all, fun i j => ?_, ?_, fun v hvImpl => ?_⟩
  · have := hs.ne i; have := hs.ne j
    rw [show coordinateWronskian D a i j / a 3 ^ 2 = la D a i j / algebraMap K F mvPolynomialInProof * (a i / a 3) * (a j / a 3) * algebraMap K F mvPolynomialInProof by
      rw [la]; field_simp, map_mul, map_mul, map_mul, one, one, mul_one, mul_one, map_mul, map_mul, w1Impl, mul_one]
    exact mul_le_of_le_one_left' (powBoundInProof_181 i j)
  · have b := s0 2 0 (all 2) (all 0)
    have := hs.ne 0; have := hs.ne 2
    rw [t0, add_sub_cancel_right] at b
    rw [show coordinateWronskian D a 2 0 / (a 3 ^ 2 * algebraMap K F (mvPolynomialInProof * polynomialMvPolynomial 1)) - a 0 / a 3 * (a 2 / a 3) =
      (la D a 2 0 / algebraMap K F mvPolynomialInProof - algebraMap K F (polynomialMvPolynomial 1)) * (a 0 / a 3) * (a 2 / a 3) / algebraMap K F (polynomialMvPolynomial 1) by
        rw [la, map_mul]; field_simp, map_div₀, map_mul, map_mul, one, one, w1Impl, mul_one, mul_one, div_one]
    exact b
  · have v1 : ‖v‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 8 ≠ 0)).1 (by
      rw [← norm_pow, hvImpl, norm_div, n1, div_one]; exact tendstoGtCoeff 2)
    let V : S.finsuppStrictBound.valuationSubring := ⟨algebraMap K F v, cardLeM v1⟩
    have baseInProof_4 := congrArg ρ (show V ^ 8 * Θ 1 = Θ 2 from Subtype.ext (by
      show algebraMap K F v ^ 8 * algebraMap K F (polynomialMvPolynomial 1) = algebraMap K F (polynomialMvPolynomial 2)
      rw [← map_pow, ← map_mul, hvImpl, div_mul_cancel₀ _ h10Impl]))
    rw [map_mul, map_pow] at baseInProof_4
    have hENNRealIdentity_3 : ρ (Y 0) - ρ (Y 1) = ρ V * (1 + ρ (Y 1)) :=
      xEqY_103 two (mul_left_cancel₀ baseInProof_2 (by rw [hboundaryEq, ← baseInProof_4]; ring))
    have no : ∀ i, S.w d (a i) = S.w d (a 3) → ρ (Y i) - ρ (Y 1) ≠ 0 := fun i h z => by
      have b : S.finsuppStrictBound (a i / a 3 - a 1 / a 3) < 1 := (hz (Y i - Y 1)).1 ((map_sub ρ _ _).trans z)
      have := (S.w d).map_add_lt (oneStrictBound_2 S d b) hd0Impl
      rw [sub_add_cancel, map_div₀, h, div_self (q3Impl _).ne'] at this
      exact this.false
    refine ⟨le_antisymm v1 (le_of_not_gt fun b => no 0 u0 (by rw [hENNRealIdentity_3, (hz V).2 (hAlgebraMapIffNorm.2 b), zero_mul])),
      le_antisymm ?_ (le_of_not_gt fun b => no 2 primrecGtUnpair ?_), (hz (Y 2 - 1 - V * (1 + Y 1))).1 ?_,
      (hz (Y 0 - Y 1 - V * (1 + Y 1))).1 ?_⟩
    · rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le v1 (by simp))
    · have b' := hAlgebraMapIffNorm.2 b
      rw [map_sub, map_one] at b'
      have := (hz (V - 1)).2 b'
      rw [map_sub, map_one] at this
      c2 two, hideal + hENNRealIdentity_3 + (1 + ρ (Y 1)) * this
    · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      linear_combination hideal + hENNRealIdentity_3
    · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      linear_combination hENNRealIdentity_3

end Arithmetic.TwoAdicEighthPowers
