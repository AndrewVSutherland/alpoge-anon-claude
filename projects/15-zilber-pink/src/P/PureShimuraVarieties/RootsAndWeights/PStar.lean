import P.PureShimuraVarieties.RootsAndWeights.Nonnegative2
import P.PureShimuraVarieties.RootsAndWeights.SmulMemIffLeftNeZeroOfSmul
import P.PureShimuraVarieties.RootsAndWeights.ExistsFullValuationSubring
import P.PureShimuraVarieties.AdelicGaloisAction.StarRingAutCartanMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.ContainsSpecialLinearCardCondition_8
open PureShimura Matrix Finset AckLeAckLtAckRightTheory K K.P PureShimura.L PureShimura.LT.A
open PureShimura.Lie (IntermediateFieldMatrixSubmoduleData FiniteDimensionalStarCondition TwoNegCondition)
open PureShimura.Top (dualNumber)

theorem powLtOne_7 {N M : ℝ} (t₀ : ℝ) (h : 2 ≤ N) (e : M = 2 * N ^ 3) : ∃ a : ℤ, |(a : ℝ)| ≤ M * |t₀| + 1 ∧
    (∀ κ, 1 ≤ N * κ → 1 < κ * (N / (M * t₀ - a)) ^ 2) ∧ ∀ t κ, |κ| ≤ N → 1 ≤ N * |t - t₀| → |κ * (N / (M * t - a)) ^ 2| < 1 := by
  obtain ⟨a, a1, a2⟩ : ∃ a : ℤ, -1 ≤ M * t₀ - a ∧ M * t₀ - a < 0 := ⟨⌊M * t₀⌋ + 1, by
    push_cast; linarith [Int.floor_le (M * t₀)], by push_cast; linarith [Int.lt_floor_add_one (M * t₀)]⟩
  have inlInr_2 : 0 < N := by linarith
  have p : 0 < M := by rw [e]; positivity
  refine ⟨a, ?_, fun κ k => ?_, fun t κ k d => ?_⟩
  · have u := abs_mul M t₀
    rw [abs_of_pos p] at u
    exact abs_le.2 ⟨by linarith [neg_abs_le (M * t₀)], by linarith [le_abs_self (M * t₀)]⟩
  · rw [div_pow, ← mul_div_assoc, one_lt_div (sq_pos_of_ne_zero a2.ne)]
    generalize M * t₀ - a = u at a1 a2
    nlinarith [mul_le_mul_of_nonneg_right k inlInr_2.le]
  · have u := abs_sub_abs_le_abs_sub (M * (t - t₀)) (-(M * t₀ - a))
    rw [abs_mul, abs_of_pos p, abs_of_pos (neg_pos.2 a2), show M * (t - t₀) - -(M * t₀ - a) = M * t - a by ring] at u
    have v : 2 * N ^ 2 ≤ M * |t - t₀| := by rw [e]; nlinarith [mul_le_mul_of_nonneg_left d (sq_nonneg N)]
    have f := pow_le_pow_left₀ (sq_nonneg N) (by nlinarith : N ^ 2 ≤ |M * t - a|) 2
    rw [sq_abs] at f
    have g : |κ| * N ^ 2 < (M * t - a) ^ 2 :=
      ((mul_lt_mul_of_pos_right (k.trans_lt (by nlinarith : N < N ^ 2)) (by positivity)).trans_eq (sq _).symm).trans_le f
    rw [abs_mul, abs_sq, div_pow, ← mul_div_assoc]
    exact (div_lt_one (lt_of_le_of_lt (by positivity) g)).2 g
theorem adjoinLeSubmodule {α : Type} {S : ℕ → Set α} (B : Finset α) (m : ∀ k, S k ⊆ S (k + 1)) (h : ∀ k, S k ⊆ B) : ∃ k ≤ #B, S (k + 1) ⊆ S k := by
  by_contra! a
  have : ∀ k ≤ #B + 1, k ≤ (S k).ncard := fun k => k.rec (fun _ => Nat.zero_le _) fun k u l =>
    (u (by omega)).trans_lt (Set.ncard_lt_ncard ⟨m k, a k (by omega)⟩ (B.finite_toSet.subset (h _)))
  have := (this _ le_rfl).trans ((Set.ncard_le_ncard (h _) B.finite_toSet).trans_eq (Set.ncard_coe_finset B))
  omega

variable {s : K.Sc} {j n r : ℕ} {L : LieLattice n} {E : dualNumber} {A : ElimZeroCondition r} {J : MatrixMvPolynomialCondition n ℝ} {θ : ℂ} {F G : Sc}
theorem nonnegativeStarIdentity (c : MatrixDerivationCondition L (s.mvPolynomialInProof_3 0)) {w v : MatrixMvPolynomialCondition n ℂ} (a : submoduleInProof_32 (s.mvPolynomialInProof_3 j) w) (b : submoduleInProof_32 (s.mvPolynomialInProof_3 j) v) : submoduleInProof_32 (s.mvPolynomialInProof_3 (j + 10)) (X L w v) := fun k =>
  natDegreeNeEval_2 (up (natDegreeNeEval_2 (up (b k)) (CastSmulEqQsmulStarSmulTheory.sBImpl c a b k))) (evalGtIdentity (subringFderivIdentity (nonnegativeInProof (c := 2) (starIdentity (s.factorialBoundIdentity _)))) (CastSmulEqQsmulStarSmulTheory.sBImpl c (fun i => up (a i)) (CastSmulEqQsmulStarSmulTheory.sBImpl c a b) k))
section
variable (cm : FiniteDimensionalStarCondition E) (hEMembership_2 : θ ∈ E) (hStarIdentity : star θ = θ) (valueNeZero_6 : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 0) θ)
include cm hEMembership_2 hStarIdentity valueNeZero_6
theorem singleInProof (σ : valuationSubringArithmeticAction) {c : ℂ} (subalgebraMatrixOfReal : c ∈ E) (cr : star c = c) (c0 : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) c) : ∃ x ∈ E, star x = x ∧ IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 (j + 7)) x ∧
    (0 < (σ c).re → 1 < (σ c).re * (σ x).re ^ 2) ∧ ∀ ρ : valuationSubringArithmeticAction, ρ θ ≠ σ θ → |(ρ c).re * (ρ x).re ^ 2| < 1 := by
  obtain ⟨N, hN⟩ : ∃ N, N = s.mvPolynomialInProof_3 (j + 2) + 1 := ⟨_, rfl⟩
  have finrankEqProd : ∀ (z : ℂ) (t : ℝ), t = z → IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 (j + 2)) z → |t| ≤ N ∧ (z ≠ 0 → 1 ≤ N * |t|) := by
    rintro _ t rfl u
    have := OptMemAlgebraicClosureIffTheory.denIsIntegral _ _ u
    rw [Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_succ, Nat.succ_eq_add_one, ← hN] at this
    exact ⟨this.1, this.2.1⟩
  have N2 : 4 ≤ s.mvPolynomialInProof_3 (j + 2) := starIdentity (s.factorialBoundIdentity _)
  have q : 2 * N ^ 3 * N + 1 ≤ s.mvPolynomialInProof_3 (j + 3) := le_trans (by
    nlinarith [N.zero_le, (N ^ 2).zero_le, (N ^ 3).zero_le, (N ^ 4).zero_le, (N ^ 5).zero_le])
    ((derivIdealSheafIterate_pow_le (a := N + 1) (b := 5) (by omega) (by omega)).trans (s.mulEqDiagonal (j + 2) 1))
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * N ^ 3 := ⟨_, rfl⟩
  have hMatrixIdentity_17 := fun ρ => starRingEndIdentity_3 cm ρ hEMembership_2 hStarIdentity
  have rc := fun ρ : valuationSubringArithmeticAction => finrankEqProd _ _ (starRingEndIdentity_3 cm ρ subalgebraMatrixOfReal cr) (up (algebraMapIff_2 ρ.toRingHom c0))
  obtain ⟨a, a1, a2, a3⟩ := powLtOne_7 (N := N) (M := M) (σ θ).re (by exact_mod_cast (by omega : 2 ≤ N)) (by exact_mod_cast hM)
  have M0 : 0 < M := hM ▸ Nat.mul_pos two_pos (Nat.pow_pos (by omega))
  rw [← hM] at q
  have k : ∀ ρ : valuationSubringArithmeticAction, (ρ (N / (M * θ - a))).re = N / (M * (ρ θ).re - a) := fun ρ => by
    rw [map_div₀, map_sub, map_mul, map_natCast, map_natCast, map_intCast, ← hMatrixIdentity_17]; norm_cast
  refine ⟨N / (M * θ - a), div_mem (natCast_mem E N) (sub_mem (mul_mem (natCast_mem E M) hEMembership_2) (intCast_mem E a)), by simp [hStarIdentity],
    evalGtIdentity (up (nonnegativeInProof (j := j + 3) (by nlinarith))) (subringFderivIdentity (constantCoeffEqAdd (evalGtIdentity (nonnegativeInProof (j := j + 3) (by nlinarith)) (up valueNeZero_6)) (up (zzImpl (j := j + 3) ?_)))),
    fun p => ?_, fun ρ d => ?_⟩
  · have := a1.trans (add_le_add_left (mul_le_mul_of_nonneg_left (finrankEqProd _ _ (hMatrixIdentity_17 σ) (up (algebraMapIff_2 σ.toRingHom valueNeZero_6))).1 M.cast_nonneg) 1)
    exact le_trans (by exact_mod_cast this) (Int.ofNat_le.2 q)
  · rw [k]; exact a2 _ (abs_of_pos p ▸ (rc σ).2 fun z => p.ne' (congrArg Complex.re z))
  · rw [k]
    exact a3 _ _ (rc ρ).1 ((finrankEqProd (ρ θ - σ θ) _ (by rw [Complex.ofReal_sub, hMatrixIdentity_17, hMatrixIdentity_17]) (constantCoeffEqAdd (up (algebraMapIff_2 ρ.toRingHom valueNeZero_6))
      (up (algebraMapIff_2 σ.toRingHom valueNeZero_6)))).2 (sub_ne_zero.2 d))
theorem polynomialIdentity_2 (valuationSubringInProof_117 : ∀ σ ρ : valuationSubringArithmeticAction, σ θ = ρ θ → LT.A.valuationSubringInProof E σ ρ) (c : MatrixDerivationCondition L (s.mvPolynomialInProof_3 0)) (hJImpl : J ∈ pts L) (P : IntermediateFieldMatrixSubmoduleData L J E A ⊤) (f : P.FullImpl)
    (h : ∀ i, submoduleInProof_32 (s.mvPolynomialInProof_3 j) (P.e i) ∧ submoduleInProof_32 (s.mvPolynomialInProof_3 j) (P.f i)) (σ₀ : valuationSubringArithmeticAction) (i : Fin r) : ∃ J' ∈ hermitianDomain L J, ∃ P' : IntermediateFieldMatrixSubmoduleData L J' E A ⊤, P'.FullImpl ∧
      (∀ k, submoduleInProof_32 (s.mvPolynomialInProof_3 (j + 34)) (P'.e k) ∧ submoduleInProof_32 (s.mvPolynomialInProof_3 (j + 34)) (P'.f k)) ∧ (∀ k, P'.μ σ₀ k = P.μ σ₀ k - A k i * P.μ σ₀ i) ∧
      ∀ σ, ¬ LT.A.valuationSubringInProof E σ σ₀ → P'.μ σ = P.μ σ := by
  have t := triImpl P
  obtain ⟨k, o⟩ := Function.ne_iff.1 (t.pairIdentity i)
  have c0 : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 (j + 1)) (P.c i) := by
    rw [(eq_mul_inv_iff_mul_eq₀ o).2 (congrFun (P.mem i).2.2 k).symm]
    exact evalGtIdentity (mulEqDiagonal ((h i).1 k)) (subringFderivIdentity ((h i).2 k))
  obtain ⟨x, x1, x2Impl, x0, powBoundInProof_2, powBoundInProof_8⟩ := singleInProof cm hEMembership_2 hStarIdentity valueNeZero_6 σ₀ (t.subalgebraMatrixOfReal i cm) (t.fderivEqZero i) c0
  exact existsFullValuationSubring cm hJImpl P f σ₀ i x1 x2Impl powBoundInProof_2 (fun ρ p => powBoundInProof_8 ρ (mt (valuationSubringInProof_117 _ _) p)) h fun v u => ⟨fun k => up (u k),
    nonnegativeStarIdentity c (fun k => up (evalGtIdentity (evalGtIdentity (up c0) x0) (up ((h i).2 k)))) (nonnegativeStarIdentity c (fun k => evalGtIdentity (evalGtIdentity (up x0) (subringFderivIdentity (constantCoeffEqAdd oneMemPow (evalGtIdentity (up c0)
      (mvPolynomialEqX x0 (starIdentity (s.factorialBoundIdentity _))))))) (up ((h i).1 k))) fun k => up (u k))⟩
end

theorem move (h : WithTopCondition F G) (evalEqPow : ProConditionCharPCondition F) (pj : MvPolynomialMulIdentityCondition F) : IsAlgClosedCharZeroCondition_3 G := fun D E r A P R ⟨b, c, _⟩ cm sp primeInProof μ w hμ => by
  classical
  obtain ⟨θ, hEMembership_2, valueNeZero_6, -, hStarIdentity, valuationSubringInProof_117, T, powerSeries, T1, T2Impl⟩ := ((evalEqPow R E b sp.1).2.2.2.2 cm).2.2
  let g := monoMvPolynomial h.1 b
  let s := starIdentity_4 0 (g.factorialBoundIdentity 1)
  have sl : ∀ j, submoduleInProof_25 (g.mvPolynomialInProof_3 j) D.L := fun j => ⟨g.factorialBoundIdentity j, c.1.trans (g.up j.zero_le), fun p q t =>
    (c.2 p q t).trans (Int.ofNat_le.2 (g.up j.zero_le))⟩
  let Q := fun k ν => ∃ y ∈ hermitianDomain D.L D.y₀, ∃ P' : IntermediateFieldMatrixSubmoduleData D.L y E A ⊤, P'.FullImpl ∧
    (∀ i, submoduleInProof_32 (s.mvPolynomialInProof_3 (34 * k)) (P'.e i) ∧ submoduleInProof_32 (s.mvPolynomialInProof_3 (34 * k)) (P'.f i)) ∧ P'.μ = ν
  have ex : ∀ {y} (P' : IntermediateFieldMatrixSubmoduleData D.L y E A ⊤) (ν : valuationSubringArithmeticAction → Fin r → ℤ), (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → ν σ' = -ν σ) →
      (∀ σ ∈ T, P'.μ σ = ν σ) → P'.μ = ν := fun P' ν u v => funext fun ρ => by
    obtain ⟨σ, m, p⟩ := T1 ρ
    rcases (valuationSubringInProof_117 _ _ p).starIdentity cm with k | k
    · rw [finsuppIdentity_13 P' k, v σ m]
      exact neg_injective ((u σ (σ.trans cjImpl) fun _ _ => rfl).symm.trans (u ρ _ fun u v => congrArg star (k u v).symm))
    · rw [endIdentityTorsionPointsEq P' k, v σ m, u σ ρ k]
  obtain ⟨k, k1Impl, k2Impl⟩ := adjoinLeSubmodule (S := fun k => (fun ν (p : T × Fin r) => ν p.1 p.2) '' {ν | Q k ν})
    (Fintype.piFinset fun _ => Icc (-1 : ℤ) 1) (fun k => Set.image_mono fun ν ⟨y, y1Impl, P', a, u, e⟩ =>
      ⟨y, y1Impl, P', a, fun i => ⟨fun l => up ((u i).1 l), fun l => up ((u i).2 l)⟩, e⟩) fun k => by
    rintro _ ⟨_, ⟨y, y1Impl, P', -, -, rfl⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun p => have := Top.U.box P' (connectedComponentIn_subset _ _ y1Impl) p.1
      mem_Icc.2 ⟨this.1 p.2, this.2 p.2⟩
  have word : ∀ ν, Q k ν → ∀ σ₀ ξ, TwoNegCondition A (ν σ₀) ξ → ∃ ν', Q k ν' ∧ ν' σ₀ = ξ ∧ ∀ σ, ¬ LT.A.valuationSubringInProof E σ σ₀ → ν' σ = ν σ := by
    rintro ν q σ₀ _ ⟨m, o, rfl⟩
    induction o with
    | z => exact ⟨ν, q, by simp, fun _ _ => rfl⟩
    | s m i _ ih =>
      obtain ⟨_, ⟨y, y1Impl, P', a, u, rfl⟩, e, d⟩ := ih
      obtain ⟨z, z1Impl, P'', a', u', b', c'⟩ := polynomialIdentity_2 (s := s) cm hEMembership_2 hStarIdentity valueNeZero_6 valuationSubringInProof_117 (sl 1).2 (connectedComponentIn_subset _ _ y1Impl) P' a u σ₀ i
      obtain ⟨_, ⟨y', y2, P₃, a₃, u₃, rfl⟩, v⟩ := k2Impl ⟨_, ⟨z, zMembership_12 y1Impl z1Impl, P'', a', u', rfl⟩, rfl⟩
      refine ⟨_, ⟨y', y2, P₃, a₃, u₃, ex P₃ P''.μ (fun _ _ => endIdentityTorsionPointsEq P'') fun σ m => funext fun l => congrFun v (⟨σ, m⟩, l)⟩,
        funext fun j => ?_, fun σ p => (c' σ p).trans (d σ p)⟩
      rw [b', e, vecMul_transpose, mulVec_add, ← sub_sub]
      exact congrArg _ (dotProduct_single (A j) _ i).symm
  have analyticAtInProof : R ≤ s.mvPolynomialInProof_3 (34 * k) := (g.up (i := 0) (j := 1)).trans (s.up (i := 0))
  have ind : ∀ T' ⊆ T, ∃ ν, Q k ν ∧ ∀ σ ∈ T, ν σ = if σ ∈ T' then μ σ else P.μ σ := fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨_, ⟨_, mem_connectedComponentIn D.mem, P, primeInProof, fun i => ⟨fun l => subringMono ((sp.2 i).1 l) analyticAtInProof,
        fun l => subringMono ((sp.2 i).2 l) analyticAtInProof⟩, rfl⟩, by simp⟩
    | insert σ T' d ih =>
      intro o
      obtain ⟨m, o⟩ := insert_subset_iff.1 o
      obtain ⟨ν, q, e⟩ := ih o
      obtain ⟨ν', q', b', c'⟩ := word ν q σ (μ σ) (by rw [e σ m, if_neg d]; exact w σ)
      refine ⟨ν', q', fun ρ k => ?_⟩
      obtain rfl | v := eq_or_ne ρ σ
      · rw [b', if_pos (mem_insert_self _ _)]
      · simp only [c' ρ fun p => v (T2Impl ρ k σ m (p θ hEMembership_2 hStarIdentity)), e ρ k, mem_insert, v, false_or]
  obtain ⟨_, ⟨y, y1Impl, P', a, u, rfl⟩, e⟩ := ind T subset_rfl
  have l : s.mvPolynomialInProof_3 (34 * k) ≤ g.mvPolynomialInProof_3 3 := by
    have r1 : r ≤ g.mvPolynomialInProof_3 1 := (pj D R _ E r A ⊤ P ⟨b, c⟩ (mem_connectedComponentIn D.mem) cm sp).1.trans (sl 1).2.1
    have b1Impl : 65536 ≤ finrankEqSubmodule (g.mvPolynomialInProof_3 1) := (g.factorialBoundIdentity 1).trans (bLePow_2 _)
    have k3 : k ≤ finrankEqSubmodule (finrankEqSubmodule (g.mvPolynomialInProof_3 1)) := k1Impl.trans (le_trans (by simp) (derivIdealSheafIterate_pow_le (a := 3) (by omega)
      ((mulLeMax (x := g.mvPolynomialInProof_3 1) powerSeries r1).trans (Nat.le_add_right _ _))))
    have z1Impl := (bLePow_2 (g.mvPolynomialInProof_3 1)).trans (bLePow_2 _)
    have z2Impl := mulLeMax (a := 35) (le_trans (by omega) (bLePow_2 (finrankEqSubmodule (g.mvPolynomialInProof_3 1)))) le_rfl
    exact (ackBound_24 4 _ _).trans ((ack_le_ack (by omega) (le_trans (by omega : g.mvPolynomialInProof_3 1 + 34 * k ≤ _) (z2Impl.trans (g.mulEqDiagonal 1 3)))).trans
      ((hasDerivAtGtAeval h.1 (g.mvPolynomialInProof_3 2)).trans (g.succImpl 2).ge))
  have p : ∀ X, g.mvPolynomialInProof_3 3 ≤ X → submoduleAddSubmonoid X P' := fun X o => ⟨SubringMonoCondition.up sp.1 (analyticAtInProof.trans (l.trans o)), fun i =>
    ⟨fun t => subringMono ((u i).1 t) (l.trans o), fun t => subringMono ((u i).2 t) (l.trans o)⟩⟩
  exact ⟨y, y1Impl, P', a, ex P' μ hμ fun σ m => (e σ m).trans (if_pos m), p _ (fin h b 3), fun t => subringMono
    ((pj D _ y E r A ⊤ P' (sl 3) y1Impl cm (p _ le_rfl)).2.2.2 yMemSubmodule t) ((g.succImpl 3).ge.trans (fin h b 4))⟩
end PureShimuraBounds.ComplexityBounds.ContainsSpecialLinearCardCondition_8
