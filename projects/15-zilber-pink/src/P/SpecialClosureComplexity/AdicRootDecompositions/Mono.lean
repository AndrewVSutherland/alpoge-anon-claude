import P.SpecialClosureComplexity.AdicCongruenceSubgroups.DerivIdealSheafIteratePowLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.ProdFilterNotMulProdFilterMemPrimeTheory
open Matrix NumberField Finset DivisorsPrimePowOneMemDivisorsTheory
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open E (snocLast)

theorem idealEqLog (l : PrImpl) {N : ℕ} (h : 0 < N) : ‖(N : ℚ_[l])‖ = ((l.1 : ℝ) ^ N.factorization l)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ l.2,
    _root_.zpow_neg, zpow_natCast]
theorem expLeY (l : PrImpl) : (1 : ℝ) < l.1 := Nat.one_lt_cast.2 l.2.one_lt
theorem xLePow {n : ℕ} {K : Type} [Field K] {v : Val K} {r s : ℝ} {g : GL (Fin n) K} (h : Bd v r g) (l : r ≤ s) : Bd v s g :=
  ⟨fun i j => (h.1 i j).trans l, fun i j => (h.2 i j).trans l⟩
theorem iffSubmoduleMemBot {n : ℕ} {K : Type} [Field K] {S : Set (FlipCondition n K)} {g : GL (Fin n) K} : g ∈ comapIffValuation_2 S ↔ ∀ a ∈ S, a * g.1 = g.1 * a :=
  ⟨fun h => h.1, fun h => ⟨h, fun a m => (Commute.units_inv_right (h a m)).eq⟩⟩
theorem castMulMulComm {n N N' : ℕ} {α : FlipCondition n ℚ} (h : MvPolynomialIsHomogeneousCondition_2 N α) (d : N ∣ N') (p : 0 < N') : MvPolynomialIsHomogeneousCondition_2 N' α := by
  obtain ⟨k, rfl⟩ := d
  obtain ⟨-, a, A, B, hA, hB⟩ := h
  have : ∀ (A : FlipCondition n ℤ) (β : FlipCondition n ℚ), SubgroupZModCondition.isAlgebraicIff A = (N : ℚ) • β → SubgroupZModCondition.isAlgebraicIff (k • A) = ((N * k : ℕ) : ℚ) • β := fun A β e => by
    rw [Nat.cast_mul, mul_comm, mul_smul, ← e]; ext; simp only [SubgroupZModCondition.isAlgebraicIff, map_apply, Matrix.smul_apply]; simp
  exact ⟨p, a, _, _, this A _ hA, this B _ hB⟩
theorem xMemZmultiples {a b : Type} {q q' : ℕ} {A : Matrix a b ℂ} (h : MatrixCastCondition q A) (d : q ∣ q') : MatrixCastCondition q' A := by
  obtain ⟨k, rfl⟩ := d
  intro i j
  have := (h i j).nsmul k
  simpa [mul_comm, mul_left_comm, mul_assoc] using this
theorem injectiveIdentity_4 (m : PrImpl → ℕ) {N : ℕ} (p : 0 < N) (h : ∀ l, l.1 ^ m l ∣ N) : ∃ M, M ∣ N ∧ ∀ l : PrImpl, M.factorization l = m l := by
  have k : ∀ a, (if h : a.Prime then m ⟨a, h⟩ else 0) ≤ N.factorization a := fun a => by
    split_ifs with e
    exacts [(e.pow_dvd_iff_le_factorization p.ne').1 (h ⟨a, e⟩), zero_le]
  let f : ℕ →₀ ℕ := Finsupp.onFinset N.factorization.support _ fun a e =>
    Finsupp.mem_support_iff.2 fun z => e (Nat.le_zero.1 (z ▸ k a))
  exact ⟨_, Nat.prod_pow_dvd_of_le_factorization (f := f) k, fun l => by
    rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (f := f) k]; exact dif_pos l.2⟩
def mono {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q q' : ℕ} (b : Bc D D₁ F ε q) (d : q ∣ q') (p : 0 < q') : Bc D D₁ F ε q' :=
  { b with
    toAffinePoint := let ⟨a, _, ⟨c₁, c₂, c₃, c₄, diagonalInProof_6, c₆⟩, e, f⟩ := b.toAffinePoint
      ⟨a, p, ⟨c₁, c₂, c₃, c₄, diagonalInProof_6.trans (Nat.cast_le.2 (Nat.le_of_dvd p d)), c₆⟩, e.trans (Int.natCast_dvd_natCast.2 d), f⟩
    rat := ⟨b.rat.1, b.rat.2.1, xMemZmultiples b.rat.2.2.1 d, xMemZmultiples b.rat.2.2.2.1 d, b.rat.2.2.2.2⟩ }
theorem integralBoundBound {n : ℕ} {U : CoeffConstantZeroCondition n} (σ : ℂ ≃+* ℂ) {a : MatrixMvPolynomialCondition n ℂ} (h : a ∈ integralBound U) : σ ∘ a ∈ integralBound U :=
  L.toCMemIntegralBound.2 fun φ => L.toCMemIntegralBound.1 h (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)
variable {D D' : Dt} {i : subalgebraInProof D D'} {c q : ℕ} {s : EmbeddingDimAddSubgroupToOverData i c q}
theorem commuteRefl (τ : periodPair_4 s) : ∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).commuteInProof ρ → ValuationAlgebraMapCondition i.F ρ (.refl ℂ) → ValuationAlgebraMapCondition s.L ρ (.refl ℂ) := by
  intro l m ρ supportEqUpdate elimMono z hz
  obtain ⟨a, a1, a0, -, a2, a3⟩ := (τ.pl l m).2.2.2.2.2.2.2.1
  have k := a3 ρ ((τ.v l).iso ρ supportEqUpdate) (ext fun x y => elimMono _ (s.fl.2.2.1 x y).2) (ext fun x y => elimMono _ (s.fl.2.2.2.2.1 x y).2)
    fun x => ⟨fun h => by simpa [Function.comp_def] using integralBoundBound ρ.symm h, integralBoundBound ρ⟩
  obtain ⟨j, valueNeZero_6⟩ := Function.ne_iff.1 a0
  obtain ⟨st, mem⟩ := s.rtImpl.1.grImpl c a a1 a2
  replace st : star (a j) = -a j := congrFun st j
  replace k : ρ (a j) = a j := congrFun k j
  have subringInProof_19 : star z ∈ s.L := (s.rtImpl.1.pt.2.2.2.2 starRingAut z hz).1
  have h1 : ρ (z + star z) = z + star z := elimMono _ (s.fl.2.1 _ (add_mem hz subringInProof_19) (by rw [star_add, star_star, add_comm]))
  have h2 : ρ ((z - star z) * a j) = (z - star z) * a j := elimMono _ (s.fl.2.1 _ (mul_mem (sub_mem hz subringInProof_19) (mem j)) (by
    rw [star_mul', st, star_sub, star_star]; ring))
  rw [map_mul, k, mul_left_inj' valueNeZero_6, map_sub] at h2
  rw [map_add] at h1
  show ρ z = z
  linear_combination (h1 + h2) / 2

set_option maxHeartbeats 800000 in
theorem swapElim (topInProof_19 : NumberFieldSubringCondition_2) (pullIdentity : CharZeroIsAlgClosedCondition_3) (logBound_4 : logBound_19) (la : MvPolynomialSubgroupCondition_28) (lb : MvPolynomialCondition_6) (analyticAtInProof : CharZeroIsAlgClosedCondition_15) (factorizationInProof_4 : MvPolynomialSubgroupCondition_23) (degreeEqPow : SubmoduleCardCondition_2) (rankOfIsUnitIsUnit : SubsemiringDepAevalIffCondition) : SubalgebraFinrankCondition_3 := by
  intro D D' c f
  by_cases sD : W.IsStarProjectionCondition D
  swap
  · exact ⟨0, 0, fun _ _ => ⟨0, fun _ _ s => (sD s.hy.1).elim⟩⟩
  obtain ⟨cbImpl, topInProof_19⟩ := topInProof_19 D sD f
  obtain ⟨c₁, hc⟩ : ∃ x, x = cbImpl + c + f + 2 := ⟨_, rfl⟩
  obtain ⟨MatrixConditionCondition, pullIdentity⟩ := pullIdentity c₁
  obtain ⟨Cb, logBound_4⟩ := logBound_4 c₁
  obtain ⟨a₁, la⟩ := la c₁
  obtain ⟨a₂, lb⟩ := lb c₁
  obtain ⟨a₃, factorizationInProof_4⟩ := factorizationInProof_4 c₁
  refine ⟨c₁, a₁ + a₂ + a₃, fun C hC => ?_⟩
  obtain ⟨x₁, la⟩ := la C (by omega)
  obtain ⟨x₂, lb⟩ := lb C (by omega)
  obtain ⟨x₃, factorizationInProof_4⟩ := factorizationInProof_4 C (by omega)
  obtain ⟨e₁, h₁⟩ : ∃ x, x = 1 + (2 * c₁).factorial + cbImpl := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ x, x = x₁ + x₂ + 4 * C + 1 + (e₁ + (e₁ + 1 + 1) * Cb) * (MatrixConditionCondition + Cb + 1) := ⟨_, rfl⟩
  refine ⟨C', fun i q s τ hf => ?_⟩
  obtain ⟨hLamEqLamSubmodule, _, natStarIdentityGt⟩ := s.fl.2.2.2.2.2.2
  obtain ⟨D₁, rNeEval, n1, hqb, ⟨b₀⟩⟩ := topInProof_19 i.F s.ε s.fl.1 hf (fun x y => (s.fl.2.2.2.1 x y).2) s.detBound.1.fa.1 (fun z =>
    s.detBound.1.mu.2.2.2.1 (by rw [← s.detBound.1.fa.2.1, z, zero_mul, zero_mulVec])) s.detBound.1.fa.2.2.1 s.detBound.1.fa.2.2.2
  obtain ⟨q₀, hq₀⟩ : ∃ x, x = q * (2 * c₁).factorial * rNeEval := ⟨_, rfl⟩
  have q0 : 0 < q₀ := hq₀ ▸ mul_pos (mul_pos s.rtImpl.1.pt.2.1 (Nat.factorial_pos _)) b₀.toAffinePoint.2.1
  have qq : q ∣ q₀ := hq₀ ▸ (dvd_mul_right _ _).mul_right _
  have b := mono b₀ (hq₀ ▸ dvd_mul_left _ _) q0
  obtain ⟨δ, w, t, δ₀, m, naturalInProof_38, torZMod, hPoly, co, m0, hm, mulIdentity_9, spanInsert_2, tb⟩ := logBound_4 D D' D₁ i c q q₀ s τ b qq (by omega) (by omega) (commuteRefl τ)
  replace pullIdentity := pullIdentity D D' D₁ i c q q₀ s τ b δ w δ₀ (hq₀ ▸ mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.2 b₀.toAffinePoint.2.2.2.1)) (by omega)
    torZMod hPoly co
  obtain ⟨q₁, hq₁⟩ : ∃ x, x = (q₀ * m) ^ (MatrixConditionCondition + Cb + 1) := ⟨_, rfl⟩
  have q1Impl : 0 < q₁ := by rw [hq₁]; positivity
  have dq : ∀ k, k ≤ MatrixConditionCondition + Cb + 1 → q₀ ^ k ∣ q₁ := fun k h =>
    hq₁ ▸ (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _).trans (pow_dvd_pow _ h)
  have d1 : q₀ ∣ q₁ := pow_one q₀ ▸ dq 1 (by omega)
  have nb : ∀ l : PrImpl, ‖((q₀ * m : ℕ) : ℚ_[l]) ^ Cb‖⁻¹ ≤ (l.1 : ℝ) ^ q₁.factorization l := fun l => by
    rw [← Nat.cast_pow, idealEqLog l (by positivity), inv_inv]
    exact pow_le_pow_right₀ (expLeY l).le ((Nat.factorization_le_iff_dvd (by positivity) q1Impl.ne').2
      (hq₁ ▸ pow_dvd_pow _ (by omega)) l)
  have pd : ∀ (l : PrImpl) x k, x ≤ k * q₁.factorization l → l.1 ^ x ∣ q₁ ^ k := fun l x k h => (pow_dvd_pow _ h).trans (by
    rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)
  have om : ∀ l ∈ τ.𝓛, ¬ τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1 → τ.a l ≤ 2 * C * q₁.factorization l :=
    fun l m h => by_contra fun k => h (by
      obtain ⟨-, -, -, tendstoGtAtTop, r1, -⟩ := τ.pl l m
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (expLeY l).le (by omega : _ ≤ 2 * τ.a l - 2 + 1)) tendstoGtAtTop.le).trans_lt ?_
      rw [pow_succ, ← mul_assoc]
      exact mul_lt_of_lt_one_left (one_pos.trans (expLeY l)) r1)
  classical
  let τ' : periodPair_4 s := { τ with
    𝓛 := τ.𝓛.filter fun l => τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1
    pl := fun l m => τ.pl l (mem_filter.1 m).1 }
  have memSupMapAddMem : ∀ l : PrImpl, existsCastSubmatrix l t ∈ G D₁.L ℚ_[l] ⊓ comapIffValuation_2 {(existsCastSubmatrix l δ).1, (existsCastSubmatrix l w).1} := fun l => ⟨((rankOfIsUnitIsUnit D₁).1 t spanInsert_2.1.1).1 l, iffSubmoduleMemBot.2 (by
    have k : ∀ a : subalgebraInProof_2 D₁.n, a.1 ∈ ({δ.1, w.1} : Set _) → (existsCastSubmatrix l a).1 * (existsCastSubmatrix l t).1 = (existsCastSubmatrix l t).1 * (existsCastSubmatrix l a).1 := fun a h => by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, show a * t = t * a from Units.ext (iffSubmoduleMemBot.1 spanInsert_2.2 _ h)]
    rintro _ (rfl | rfl)
    exacts [k δ (Or.inl rfl), k w (Or.inr rfl)])⟩
  have key : ∀ l : PrImpl, ∃ (tendstoGtCoeff : SubsemiringDepSubringCondition D₁.n l) (K' P : _) (e : _) (x I J : ℕ), idealMvPolynomial_2 D₁.L K' P (existsCastSubmatrix l δ) (existsCastSubmatrix l w) tendstoGtCoeff e x I J ∧
      l.1 ^ x ∣ q₁ ^ C' * τ'.N ^ 2 ∧ (l.1 ∣ i.p * i.p' → x = 0) ∧ (l.1 = 3 → 0 < x) ∧ (¬ τ.B → tendstoGtCoeff = existsCastSubmatrix l t) ∧
      (l ∈ τ'.𝓛 → ∃ d : subInProof_13 D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (existsCastSubmatrix l δ) (existsCastSubmatrix l w) tendstoGtCoeff, 0 < x ∧ K' = d.K' ∧ P = d.P C ∧
        e = d.e ∧ I * l.1 ^ τ.a l ≤ l.1 ^ (C' * q₁.factorization l) * J ∧
        b.SubmoduleParSubalgebraMatrixBindData (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x) ∧ (l ∉ τ'.𝓛 → (τ.B → tendstoGtCoeff = 1) ∧ K' = subgroupInProof_7 D₁.L l ∧
        P = mvPolynomialInProof_23 D₁.L (subIffIdeal l) (l.1 ^ (3 * x))⁻¹ ∧ e = 0 ∧ I = 1 ∧ J = 1) := fun l => by
    by_cases matrixIdentity_5 : l ∈ τ'.𝓛
    · have m' := (mem_filter.1 matrixIdentity_5).1
      have a0 := (τ.pl l m').2.1
      obtain ⟨-, t₀, d, -, prodEqZero⟩ := pullIdentity l m' (q₁.factorization l) (by
        simpa using (Nat.factorization_le_iff_dvd (by positivity) q1Impl.ne').2 (dq MatrixConditionCondition (by omega)) l)
      have natDegreeBound : ∀ x, x ≤ C' → l.1 ^ (2 * τ.a l + x * q₁.factorization l) ∣ q₁ ^ C' * τ'.N ^ 2 := fun x h => by
        rw [add_comm, pow_add, pow_mul' _ 2]
        exact mul_dvd_mul (pd l _ _ (Nat.mul_le_mul_right _ h)) (pow_dvd_pow_of_dvd (dvd_prod_of_mem _ matrixIdentity_5) 2)
      have up : ∀ x J, x ≤ C' → l.1 ^ (x * q₁.factorization l) * J ≤ l.1 ^ (C' * q₁.factorization l) * J := fun x J h =>
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right l.2.pos (Nat.mul_le_mul_right _ h))
      by_cases hB : τ.B
      · obtain ⟨I, J, lo, addBound_2⟩ := lb _ _ _ _ _ _ _ _ _ d hB
        exact ⟨_, _, _, _, _, I, J, lo, natDegreeBound _ (by omega), fun h => ((τ.pl l m').1 h).elim, fun _ => by omega, fun h => (h hB).elim,
          fun _ => ⟨d, by omega, rfl, rfl, rfl, addBound_2.trans (up _ _ (by omega)), prodEqZero⟩, fun h => (h matrixIdentity_5).elim⟩
      · let d' : subInProof_13 D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (existsCastSubmatrix l δ) (existsCastSubmatrix l w) (existsCastSubmatrix l t) := { d with
          valuationLePow := ⟨d.valuationLePow.1, d.valuationLePow.2.1, d.valuationLePow.2.2.1, xLePow (((tb l).2.2 m').2 _ _ d prodEqZero) (nb l)⟩
          tt := ⟨memSupMapAddMem l, fun h => (hB h).elim, d.tt.2.2⟩ }
        obtain ⟨J, lo, addBound_2⟩ := la _ _ _ _ _ _ _ _ _ d' hB
        exact ⟨_, _, _, _, _, 1, J, lo, natDegreeBound _ (by omega), fun h => ((τ.pl l m').1 h).elim, fun _ => by omega, fun _ => rfl,
          fun _ => ⟨d', by omega, rfl, rfl, rfl, (one_mul _).trans_le (addBound_2.trans (up _ _ (by omega))), prodEqZero⟩, fun h => (h matrixIdentity_5).elim⟩
    obtain ⟨x, x1, x2Impl, powBoundInProof_2, powBoundInProof_8⟩ : ∃ x, x ≤ C' * q₁.factorization l ∧ (l.1 ∣ i.p * i.p' → x = 0) ∧ (l.1 = 3 → 0 < x) ∧
        Bd (subIffIdeal l) (l.1 ^ x) (existsCastSubmatrix l t) := by
      by_cases pp : l.1 ∣ i.p * i.p'
      · exact ⟨0, zero_le, fun _ => rfl, fun h => absurd (Nat.eq_one_of_dvd_coprimes s.hy.2.2.2.2.2.1 pp h.dvd) l.2.ne_one,
          (pow_zero (l.1 : ℝ)).symm ▸ (tb l).1 pp⟩
      refine ⟨_, le_rfl, fun h => (pp h).elim, fun h => mul_pos (by omega) (l.2.factorization_pos_of_dvd q1Impl.ne' (Dvd.dvd.trans (by
        rw [h, hq₀]; exact ((Nat.dvd_factorial three_pos (by omega)).mul_left _).mul_right _) d1)), ?_⟩
      have := Nat.mul_le_mul_right (q₁.factorization l) (by omega : 4 * C + 1 ≤ C')
      by_cases m' : l ∈ τ.𝓛
      · have := om l m' fun h => matrixIdentity_5 (mem_filter.2 ⟨m', h⟩)
        refine xLePow ((tb l).2.2 m').1 ((mul_le_mul_of_nonneg_right (nb l) (by positivity)).trans ?_)
        rw [← pow_add]
        exact pow_le_pow_right₀ (expLeY l).le (by linarith)
      · exact xLePow ((tb l).2.1 m') ((nb l).trans (pow_le_pow_right₀ (expLeY l).le (Nat.le_mul_of_pos_left _ (by omega))))
    by_cases hB : τ.B
    · exact ⟨1, _, _, 0, x, 1, 1, analyticAtInProof _ _ _ _ _ _ _ _ (one_mem _) (xLePow ⟨matrixMatrix_2, matrixMatrix_2⟩ (one_le_pow₀ (expLeY l).le)) powBoundInProof_2,
        (pd l _ _ x1).mul_right _, x2Impl, powBoundInProof_2, fun h => (h hB).elim, fun h => (matrixIdentity_5 h).elim, fun _ => ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, _, 0, x, 1, 1, analyticAtInProof _ _ _ _ _ _ _ _ (memSupMapAddMem l) powBoundInProof_8 powBoundInProof_2, (pd l _ _ x1).mul_right _, x2Impl, powBoundInProof_2, fun _ => rfl,
        fun h => (matrixIdentity_5 h).elim, fun _ => ⟨fun h => (hB h).elim, rfl, rfl, rfl, rfl, rfl⟩⟩
  choose tendstoGtCoeff K' P e x I J k1Impl k2Impl k3 k4 k5 k6 frameInProof_6 using key
  choose d k6 using k6
  have inlInr_2 : 0 < q₁ ^ C' * τ'.N ^ 2 := mul_pos (pow_pos q1Impl _) (pow_pos (prod_pos fun l _ => pow_pos l.2.pos _) _)
  obtain ⟨M, M1Impl, M2⟩ := injectiveIdentity_4 x inlInr_2 k2Impl
  have M0 := Nat.pos_of_dvd_of_pos M1Impl inlInr_2
  have AlgebraicNumbersMatrixIntermediate : ∀ l : PrImpl, l.1 ∣ M ↔ 0 < x l := fun l => by rw [l.2.dvd_iff_one_le_factorization M0.ne', M2]; rfl
  have IsLeastCondition : ∀ l : PrImpl, l ∈ M.primeFactors.subtype Nat.Prime ↔ l.1 ∣ M := fun l =>
    mem_subtype.trans ((Nat.mem_primeFactors_of_ne_zero M0.ne').trans (and_iff_right l.2))
  refine ⟨τ', q₁, ?_, ?_, ⟨⟨D₁, mono b d1 q1Impl, M, δ, w, ⟨K', P, tendstoGtCoeff, e, I, J, _, ⟨b.toAffinePoint.1, M0, (AlgebraicNumbersMatrixIntermediate ⟨3, Nat.prime_three⟩).2 (k4 _ rfl), IsLeastCondition⟩,
    fun l => (M2 l).symm ▸ k1Impl l, ?_⟩, d, ⟨qq.trans d1, by omega, by omega, Nat.coprime_of_dvd fun k mulIdentity_5 a b =>
      ((AlgebraicNumbersMatrixIntermediate ⟨k, mulIdentity_5⟩).1 a).ne' (k3 _ b), M1Impl⟩, ⟨naturalInProof_38, torZMod, fun a h => ⟨(mulIdentity_9 a h).1, castMulMulComm (mulIdentity_9 a h).2.1 (dq _ (by omega)) q1Impl, (mulIdentity_9 a h).2.2⟩⟩,
    fun l m => let ⟨a, b, c, d, e, f⟩ := k6 l m; ⟨(IsLeastCondition l).2 ((AlgebraicNumbersMatrixIntermediate l).2 a), b, c, d, e, (mem_filter.1 m).2, f.on, f.off⟩,
    fun l m => (M2 l).symm ▸ (frameInProof_6 l m).2⟩⟩⟩
  · have IsOpenConvexCondition : 2 ≤ q + 2 := by omega
    have h0 : q₀ ≤ (q + 2) ^ e₁     := by
      rw [hq₀, h₁, pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by rw [pow_one]; omega) (addBound_15 IsOpenConvexCondition _)) (hqb.trans (Nat.pow_le_pow_left (by omega) _))
    refine hq₁ ▸ (derivIdealSheafIterate_pow_le (a :=     e₁ + (e₁ + 1 + 1) * Cb) ?_ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    rw [pow_add]
    exact Nat.mul_le_mul h0 (hm.trans (derivIdealSheafIterate_pow_le (addLePow_3 IsOpenConvexCondition h0 (IsOpenConvexCondition.trans_eq (pow_one _).symm)) _))
  · rw [periodPair_4.N, ← prod_filter_not_mul_prod_filter τ.𝓛 fun l => τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (pow_pos q1Impl _) (prodMemAsIdeal _ _ fun l m => pd l _ _
      ((om l (mem_filter.1 m).1 (mem_filter.1 m).2).trans (Nat.mul_le_mul_right _ (by omega)))))
  · by_cases hB : τ.B
    · obtain ⟨a, a1, a2⟩ := degreeEqPow D₁ b.toAffinePoint.1 τ'.𝓛 tendstoGtCoeff M M0 (fun l m => (factorizationInProof_4 _ _ _ _ _ _ _ _ _ (d l m) hB).1) fun l m => (frameInProof_6 l m).1 hB
      exact ⟨a, a1, fun l => (k1Impl l).subMembership.2.2.1 (by rw [← M2, ← idealEqLog l M0]; exact a2 l)⟩
    · exact ⟨t, spanInsert_2.1, fun l => by rw [k5 l hB, inv_mul_cancel]; exact one_mem _⟩

end PureShimura.AdicIndexBounds.ProdFilterNotMulProdFilterMemPrimeTheory
