import P.SpecialClosureComplexity.AdicCongruenceSubgroups.IndexDivisors
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.DivisorsPrimePowOneMemDivisorsTheory
open Matrix NumberField Finset
open W (aevalIff_2 PrimeMatrixCondition)
open SpecialClosureComplexity (SubmoduleSubmoduleCondition)

theorem addLePow_3 {W a b x y : ℕ} (h : 2 ≤ W) (p : x ≤ W ^ a) (q : y ≤ W ^ b) : x + y ≤ W ^ (a + b + 1) := by
  have := Nat.pow_le_pow_right (by omega : 0 < W) (Nat.le_add_right a b)
  have := Nat.pow_le_pow_right (by omega : 0 < W) (Nat.le_add_left b a)
  rw [pow_succ]; nlinarith
theorem derivIdealSheafIterate_pow_le {W a x : ℕ} (p : x ≤ W ^ a) (k : ℕ) : x ^ k ≤ W ^ (a * k) := pow_mul W a k ▸ Nat.pow_le_pow_left p k
theorem addBound_15 {W : ℕ} (h : 2 ≤ W) (c : ℕ) : c ≤ W ^ c := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h c)
theorem logBound_412 {V N a k m : ℕ} (v : 2 ≤ V) (l : a < k) (h : m ≤ 2 * N ^ a) : Real.log m ≤ ((V * (Nat.log 2 N + 1)) ^ k : ℕ) := by
  have h1 : m ≤ 2 ^ ((V * (Nat.log 2 N + 1)) ^ k) := by
    refine (h.trans (Nat.mul_le_mul_left 2 (derivIdealSheafIterate_pow_le (Nat.lt_pow_succ_log_self one_lt_two N).le _))).trans ?_
    rw [← pow_succ']
    refine Nat.pow_le_pow_right two_pos ?_
    have := Nat.mul_le_mul ((Nat.succ_le_of_lt l).trans (addBound_15 v k)) (Nat.le_self_pow (by omega : k ≠ 0) (Nat.log 2 N + 1))
    rw [← mul_pow] at this
    refine le_trans ?_ this
    simp only [Nat.succ_eq_add_one]
    nlinarith
  rcases Nat.eq_zero_or_pos m with rfl | m0
  · simp only [Nat.cast_zero, Real.log_zero, Nat.cast_nonneg]
  refine (Real.log_le_log (Nat.cast_pos.2 m0) (Nat.cast_le.2 h1)).trans ?_
  rw [Nat.cast_pow, Real.log_pow]
  exact mul_le_of_le_one_right (by positivity) ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
theorem succLeMul {u x : ℕ} (h : 2 ≤ u) (p : 0 < x) : x.succ ≤ u * x := by rw [Nat.succ_eq_add_one]; nlinarith
theorem prodMemAsIdeal (s : Finset PrImpl) (a : PrImpl → ℕ) {N : ℕ} (h : ∀ l ∈ s, l.1 ^ a l ∣ N) : ∏ l ∈ s, l.1 ^ a l ∣ N :=
  Finset.prod_dvd_of_isRelPrime (fun l _ l' _ d => Nat.coprime_iff_isRelPrime.1
    (Nat.coprime_pow_primes _ _ l.2 l'.2 fun e => d (Subtype.ext e))) h
theorem submoduleSubmodule_6 {D : Dt} {Γ} {A A' : Set (MatrixMvPolynomialCondition D.n ℝ)} {d d' : ℕ} (h : SubmoduleSubmoduleCondition D Γ A d) (s : A' ⊆ A) (l : d ≤ d') : SubmoduleSubmoduleCondition D Γ A' d' :=
  let ⟨m, U, x, f, a, b, c⟩ := h; ⟨m, U, x, f, a.trans l, b, fun y k => c y (s k)⟩
variable {D D' : Dt} {i : subalgebraInProof D D'} {c q c₁ C C' q₁ : ℕ} {s : EmbeddingDimAddSubgroupToOverData i c q} {τ : periodPair_4 s}
theorem mvPolynomialInProof_4 (κ : SubalgebraSubgroupFactorizationData τ c₁ C C' q₁) : 0 < ∏ l ∈ κ.g.T, κ.g.I l ∧ (∏ l ∈ κ.g.T, κ.g.I l) * τ.N ≤ q₁ ^ C' * ∏ l ∈ κ.g.T, κ.g.J l := by
  refine ⟨prod_pos fun l _ => ?_, ?_⟩
  · obtain ⟨𝒱, a, -, b⟩ := (κ.g.lo l).differentiableOnIdentity
    obtain ⟨_, -, m, -⟩ := b 1 (one_mem _)
    exact (card_pos.2 ⟨_, m⟩).trans_le a
  have constantCoeffEqAdd : τ.𝓛 ⊆ κ.g.T := fun l m => (κ.on l m).1
  rw [← prod_subset constantCoeffEqAdd fun l _ m => (κ.off l m).2.2.2.1, ← prod_subset constantCoeffEqAdd fun l _ m => (κ.off l m).2.2.2.2, periodPair_4.N,
    ← prod_mul_distrib]
  refine (prod_le_prod' fun l m => (κ.on l m).2.2.2.2.1).trans ?_
  rw [prod_mul_distrib]
  refine Nat.mul_le_mul_right _ (Nat.le_of_dvd (pow_pos κ.b.toAffinePoint.2.1 _) (prodMemAsIdeal _ _ fun l _ => ?_))
  rw [pow_mul']
  exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _

set_option maxHeartbeats 800000 in
theorem coreSize : SubmoduleSizeNumberFieldCondition := by
  intro S polynomialMvPolynomial injectiveIdentity divisorsInProof swapElim addGtCard mulIdentityPos_2 set subsemiringDep_9 onePointReplace subtypeEqIdeal valuationEqOne_13 D D' cr
  have sD : W.IsStarProjectionCondition D := let ⟨_, _, _, _, _, _, _, _, h⟩ := cr; h.cut.existsMvPolynomialIdeal.1
  obtain ⟨a₁, injectiveIdentity⟩ := injectiveIdentity D D' sD
  obtain ⟨a₂, divisorsInProof⟩ := divisorsInProof D D'
  obtain ⟨a₃, subsemiringDep_9⟩ := subsemiringDep_9 D D'
  obtain ⟨c, hc⟩ : ∃ c, c = a₁ + a₂ + a₃ := ⟨_, rfl⟩
  obtain ⟨n, CsImpl, injectiveIdentity⟩ := injectiveIdentity c (by omega) (20 * c ^ 6)
  obtain ⟨MvPolynomialTotalDegreeCondition, divisorsInProof⟩ := divisorsInProof c (by omega)
  obtain ⟨C₃, subsemiringDep_9⟩ := subsemiringDep_9 c (by omega)
  obtain ⟨c₁, b₁, swapElim⟩ := swapElim D D' c n
  obtain ⟨b₂, onePointReplace⟩ := onePointReplace C₃ c c₁
  obtain ⟨b₃, subtypeEqIdeal⟩ := subtypeEqIdeal c c₁
  obtain ⟨C', swapElim⟩ := swapElim (b₁ + b₂ + b₃) (by omega)
  obtain ⟨k₁, onePointReplace⟩ := onePointReplace (b₁ + b₂ + b₃) C' (by omega)
  obtain ⟨k₂, subtypeEqIdeal⟩ := subtypeEqIdeal (b₁ + b₂ + b₃) C' (by omega)
  obtain ⟨caImpl, mulIdentityPos_2⟩ := mulIdentityPos_2 c₁
  obtain ⟨padicIntDistinct, r, z, polynomialMvPolynomial⟩ := polynomialMvPolynomial D cr c₁
  refine ⟨n + c₁, fun j => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = k₁ + k₂ + 9 * c₁ ^ 2 + 4 := ⟨_, rfl⟩
  obtain ⟨e₃, h₃⟩ : ∃ e, e = (7 * padicIntDistinct + 1 + 1) * caImpl := ⟨_, rfl⟩
  obtain ⟨e₄, h₄⟩ : ∃ e, e = 1 + e₃ + C' + k * j + k := ⟨_, rfl⟩
  obtain ⟨e₅, h₅⟩ : ∃ e, e = (CsImpl + (C' + e₄)) * MvPolynomialTotalDegreeCondition * 3 := ⟨_, rfl⟩
  obtain ⟨cd, valuationEqOne_13⟩ := valuationEqOne_13 e₅
  obtain ⟨e₆, h₆⟩ : ∃ e, e = ((CsImpl + 1 + 1) * C' + 1 + 1) * e₅ + cd * cd := ⟨_, rfl⟩
  refine ⟨e₆ + CsImpl + CsImpl * MvPolynomialTotalDegreeCondition + 3, fun y y' U U' t B β e e' ψ P gp ex totalDegreeIffEval mapDomainEqDegree => ?_⟩
  obtain ⟨K, hAbsNormMulFinprodFinitePlaceEqOne, k1Impl, k2Impl, injectiveIdentity⟩ := injectiveIdentity P
  refine ⟨K, hAbsNormMulFinprodFinitePlaceEqOne, by omega, fun p E x 𝔱 δ pp hP tor grImpl => ?_⟩
  obtain ⟨addSubmonoidInProof_2, injectiveIdentity⟩ := injectiveIdentity y U t E x 𝔱 δ hP tor
  refine ⟨addSubmonoidInProof_2.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun p' x' divisorsInProof_3 δ' N hMulEqSubEqZero _ c3Impl subsemiringDepEqCast_2 hClsIdentity ir hN => ?_⟩
  obtain ⟨q, hq, ⟨s⟩⟩ := injectiveIdentity y' U' B β e e' ψ p p' x' divisorsInProof_3 δ' N gp ex totalDegreeIffEval mapDomainEqDegree pp hMulEqSubEqZero c3Impl grImpl subsemiringDepEqCast_2 hClsIdentity ir hN
  have inlInr_2 : 0 < N := hN.1.1
  obtain ⟨W, hW⟩ : ∃ W, W = B + E + p + p' + 2 := ⟨_, rfl⟩
  rw [← hW] at hq ⊢
  have IsOpenConvexCondition : 2 ≤ W := by omega
  rcases divisorsInProof _ q s with h | ⟨τ₀, h⟩
  · exact Or.inl (h.trans ((derivIdealSheafIterate_pow_le hq _).trans (Nat.pow_le_pow_right (by omega) (by omega))))
  obtain ⟨τ, q₁, hq₁, h', ⟨κ⟩⟩ := swapElim _ q s τ₀ k1Impl
  replace h : N ≤ _ := h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul hq h') _)
  have nonUnitalSubalgebra : τ.N ≤ N := Nat.le_of_dvd inlInr_2 (prodMemAsIdeal _ _ fun l m => (τ.pl l m).2.2.1)
  have powerSeries : 0 < N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 inlInr_2.ne'⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (q₁ + W) * N.divisors.card * (Nat.log 2 N + 1) := ⟨_, rfl⟩
  have u1 : (q₁ + W) * N.divisors.card ≤ u := hu ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have primrecGtUnpair : q₁ + W ≤ u := (Nat.le_mul_of_pos_right _ powerSeries).trans u1
  have u0 : 0 < u := by omega
  have up : ∀ {a b x}, x ≤ u → a ≤ b → x ^ a ≤ u ^ b := fun h l => (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right u0 l)
  by_cases factorialBound : τ.N ≤ u ^ e₄
  · left
    have h1 : N ^ 3 ≤ u ^ e₅ := h₅ ▸ derivIdealSheafIterate_pow_le (h.trans (derivIdealSheafIterate_pow_le (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (up (by omega) le_rfl) (Nat.mul_le_mul (up (by omega) le_rfl) factorialBound)) _)) 3
    have h2 := (valuationEqOne_13 (2 ^ Nat.log 2 N) (by positivity)).1
    rw [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range] at h2
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul (derivIdealSheafIterate_pow_le (addLePow_3 IsOpenConvexCondition (hq₁.trans (derivIdealSheafIterate_pow_le (addLePow_3 IsOpenConvexCondition hq
      (IsOpenConvexCondition.trans_eq (pow_one W).symm)) _)) (pow_one W).ge) e₅) (valuationEqOne_13 N inlInr_2).1)
      (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 inlInr_2.ne')))
    rw [← mul_pow, ← mul_pow, ← hu] at h3
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by omega : e₆ ≤ _))
    rw [h₆, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (addBound_15 IsOpenConvexCondition _))
    refine Nat.le_of_mul_le_mul_right (c := N * N) ?_ (by positivity)
    linarith
  right
  replace factorialBound := not_le.1 factorialBound
  obtain ⟨lv, matrixInProof_35, R, R', r1, r2, addBound, zMod_4, hboundaryEq, hideal⟩ := addGtCard _ _ _ _ κ.g
  obtain ⟨𝒢, g1, g2⟩ := onePointReplace _ _ _ _ s τ q₁ κ
  obtain ⟨expSymElim, genIdentity⟩ := mvPolynomialInProof_4 κ
  have n1 : κ.D₁.n ≤ c₁ := le_trans (Nat.le_add_right _ _) κ.num.2.1
  have M3Impl : κ.M ≤ N ^ 3 := (Nat.le_of_dvd (mul_pos (pow_pos κ.b.toAffinePoint.2.1 _) (pow_pos (by omega) _)) κ.num.2.2.2.2).trans (by
    rw [pow_succ' N 2]
    exact Nat.mul_le_mul ((up (by omega) (by omega)).trans (factorialBound.le.trans nonUnitalSubalgebra)) (Nat.pow_le_pow_left nonUnitalSubalgebra 2))
  have toAffinePoint := κ.b.toAffinePoint.2.2.1
  obtain ⟨⟨w, emb, -⟩, -⟩ := polynomialMvPolynomial κ.D₁ (idealEqTop ℚ κ.b.ι) (q₁ + 3) 3 κ.b.toAffinePoint.1 n1 ⟨let ⟨a, a0, a1, a2⟩ := toAffinePoint.1; ⟨a, a0, by omega, a2⟩,
    toAffinePoint.2.1, toAffinePoint.2.2.1, toAffinePoint.2.2.2.1, toAffinePoint.2.2.2.2.1.trans (by push_cast; omega), toAffinePoint.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)
  have hMap_4 : u ≤ u ^ k := (pow_one u).ge.trans (up le_rfl (by omega))
  have logLeNatAbs : ∀ m : ℕ, m ≤ 2 * N ^ (9 * c₁ ^ 2 + 3) → Real.log m ≤ (u ^ k : ℕ) := fun m h => hu ▸
    logBound_412 (le_trans (by omega) (Nat.le_mul_of_pos_right _ powerSeries)) (by omega) h
  have := Nat.pow_le_pow_left n1 2
  refine ⟨κ.D₁, κ.g.Γ, κ.M, κ.b.algebraicIndependentEqZero R, 𝒢, u ^ k, (∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃, _, set _ _ _ _ _ κ.b s.detBound.1.fa.2.2.1 _ _ _ _ _
    (by omega) lv (fun a m => ⟨(r2 m).1, matrixInProof_35 a (r2 m)⟩) (by exact_mod_cast (by omega : 2 ≤ u ^ k)) (Nat.cast_le.2 (by omega))
    (logLeNatAbs _ (M3Impl.trans ((Nat.pow_le_pow_right inlInr_2 (by omega)).trans (Nat.le_mul_of_pos_left _ two_pos))))
    (logLeNatAbs _ (addBound.trans (Nat.mul_le_mul_left 2 ((derivIdealSheafIterate_pow_le M3Impl _).trans (Nat.pow_le_pow_right inlInr_2 (by omega)))))), g1 R r2 zMod_4,
    κ.num.2.2.2.1, M3Impl.trans (Nat.pow_le_pow_right inlInr_2 (by omega)), by omega, Nat.lt_succ_self _, submoduleSubmodule_6
      (mulIdentityPos_2 _ _ _ _ _ q₁ _ _ _ κ.g n1 emb κ.mulIdentity_9.1 _ (toAffinePoint.2.2.2.1 x s.rtImpl.1.pt.1.1) κ.mulIdentity_9.2.2) ?_ (Nat.mul_le_mul_left _ ?_),
    subtypeEqIdeal _ _ _ _ s τ q₁ κ k2Impl E _ _ R R' r1 hboundaryEq ((up (by omega) (by omega)).trans_lt factorialBound) (up (by omega) (by omega)) ?_,
    fun G _ ρ ρ' residueEqZero h => ?_⟩
  · rintro _ ⟨_, m, rfl⟩
    obtain ⟨a, m', rfl⟩ := mem_image.1 m
    exact ⟨a, r2 m', (congrArg (· *ᵥ x) (L.mulIdentity_4 _ _)).trans (mulVec_mulVec _ _ _).symm⟩
  · have hDivisors : 2 ≤ u := by omega
    rw [h₃, add_assoc]
    exact derivIdealSheafIterate_pow_le (addLePow_3      hDivisors (derivIdealSheafIterate_pow_le (addLePow_3 hDivisors (le_trans (by omega) (pow_one u).ge : q₁ ≤ _) (addBound_15 hDivisors 5)) padicIntDistinct)
      (le_trans (by omega) (pow_one u).ge)) caImpl
  · rw [hideal]
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ ((Nat.mul_le_mul_left _ factorialBound.le).trans genIdentity)) (pow_pos κ.b.toAffinePoint.2.1 C')
    have h1 : ((q₁ + E) * N.divisors.card) ^ k₂ ≤ u ^ k := up ((Nat.mul_le_mul_right _ (by omega)).trans u1) (by omega)
    have h2 : q₁ ^ C' ≤ u ^ C' := up (by omega) le_rfl
    have h3 : 0 < (∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃ * (u ^ k) ^ j := by positivity
    calc _ ≤ u ^ C' * (u * ((∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃ * (u ^ k) ^ j) * u ^ k) :=
          Nat.mul_le_mul h2 (Nat.mul_le_mul (succLeMul (by omega) h3) h1)
      _ = _ := by rw [h₄]; ring
  · obtain ⟨G₁, a, b, d⟩ := g2 G ρ residueEqZero fun l m ϱ li => subsemiringDep_9 _ q s τ l m G ρ ρ' ϱ ⟨residueEqZero, h⟩ li
    exact ⟨G₁, a, b.trans (up ((Nat.mul_le_mul_right _ (by omega)).trans u1) (by omega)), d⟩

end PureShimura.AdicIndexBounds.DivisorsPrimePowOneMemDivisorsTheory
