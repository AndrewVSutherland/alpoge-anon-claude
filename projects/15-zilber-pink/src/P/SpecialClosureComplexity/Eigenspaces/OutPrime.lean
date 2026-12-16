import P.SpecialClosureComplexity.Eigenspaces.PowMulPowEqOneFx

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations.A
open Matrix Filter Topology IsUltrametricDist PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Module
open NormedSpace (exp)
open E (canonicalHeights_3 subfieldInProof_2 subringInProof_13)
open SpecialClosureComplexity (adjoinFiniteDimensional PrimeValuationPrimesCondition)
open E.ContinuousOnPiNormIntLeOneTheory (mvPolynomialIdentity_8)
variable {l : ℕ} [Fact l.Prime] {D : Dt} {π π' : FlipCondition D.n ℚ}

theorem mulEqNorm_4 (r : ValuationSubmonoidCondition D.L π π') (mk : lieInProof D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X)
    (ny : ad D.L ℝ y * idealEqFinrank ℝ π = idealEqFinrank ℝ π * ad D.L ℝ y) {s s' : FlipCondition D.n ℚ_[l]} (i : s * s' = 1)
    (as : CharZeroDetCondition D.L (idealEqFinrank ℚ_[l] π) (idealEqFinrank ℚ_[l] π') s) {a : MatrixMvPolynomialCondition D.n ℚ_[l]} (measureInProof_2 : a ∈ LinearMap.range (idealEqFinrank ℚ_[l] π).mulVecLin) (sumLeMul : ‖a‖ ≤ 1)
    (h : ∀ b ∈ LinearMap.range (idealEqFinrank ℚ_[l] π).mulVecLin, (ad D.L ℚ_[l] a *ᵥ ad D.L ℚ_[l] a *ᵥ b = 0 → ad D.L ℚ_[l] a *ᵥ b = 0) ∧
      (ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧ ∀ b' ∈ LinearMap.range (idealEqFinrank ℚ_[l] π).mulVecLin, ad D.L ℚ_[l] a *ᵥ b' = 0 →
        ad D.L ℚ_[l] b *ᵥ b' = 0)) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ subfieldInProof_2 D l M, ∃ (j : ℕ) (v v' w : FlipCondition D.n ℚ_[l]), 0 < j ∧ v * v' = 1 ∧ CharZeroDetCondition D.L (idealEqFinrank ℚ_[l] π) (idealEqFinrank ℚ_[l] π') v ∧ ‖v - 1‖ < ε ∧
      CharZeroDetCondition D.L (idealEqFinrank ℚ_[l] π) (idealEqFinrank ℚ_[l] π') w ∧ ‖w - 1‖ < ε ∧ idealEqFinrank ℚ_[l] τ = v * s ^ j * v' * w := by
  have pderivGt := r.map ℚ_[l]
  obtain ⟨b, b1Impl, dec⟩ := computablePredGtPrime_3 (pderivGt.lieSub a measureInProof_2) fun x m => (h x m).1
  have polynomialMvPolynomial : ∀ (K : Type) [Field K] (P P' : FlipCondition D.n K), ValuationSubmonoidCondition D.L P P' → (isKillingDistinct D.L K).det ≠ 0 → ∀ x,
      ad D.L K ((P + P' * (1 - P)) *ᵥ x) * P = P * ad D.L K ((P + P' * (1 - P)) *ᵥ x) := fun K _ P P' r u x => by
    rw [add_mulVec, ← mulVec_mulVec, addIdentity_2, add_mul, mul_add, r.sub, (r.notBallCountable u _).1, (r.notBallCountable u _).2]
  let V : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ) := (nonUnitalSubalgebra (idealEqFinrank ℝ π) 0).toSubmodule.comap (matrixInProof_14 D.L ℝ)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = π + π' * (1 - π) := ⟨_, rfl⟩
  have hEqInProof_53 : idealEqFinrank ℝ Θ = idealEqFinrank ℝ π + idealEqFinrank ℝ π' * (1 - idealEqFinrank ℝ π) := by rw [hΘ, map_add, map_mul, map_sub, map_one]
  have ty : idealEqFinrank ℝ Θ *ᵥ y = y := by
    rw [hEqInProof_53, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, (r.map ℝ).hCIdentity_2 _ ((r.map ℝ).arithmeticActionImpl ny), add_sub_cancel]
  have k1Impl : Continuous fun t : MatrixMvPolynomialCondition D.n ℝ => idealEqFinrank ℝ Θ *ᵥ t := continuous_const.matrix_mulVec continuous_id
  have mvPolynomialInProof := (k1Impl.subtype_mk (p := (· ∈ V)) fun t => ⟨hEqInProof_53 ▸ polynomialMvPolynomial ℝ _ _ (r.map ℝ) (detNeZero D.mem) t, mul_zero _⟩).tendsto' y
    ⟨y, ny, mul_zero _⟩ (Subtype.ext ty)
  have k2Impl : Tendsto (fun t => ‖idealEqFinrank ℚ_[l] π *ᵥ t - a‖) (𝓝 a) (𝓝 0) :=
    ((continuous_const.matrix_mulVec continuous_id).sub continuous_const).norm.tendsto' a 0
      (norm_eq_zero.2 (sub_eq_zero.2 (pderivGt.zModIff.1 measureInProof_2)))
  obtain ⟨t, ⟨⟨x, -, hx, casesZero, matrixAddBoundGt⟩, pd⟩, d1, d2⟩ := valuationSubringInProof_3 ((mvPolynomialInProof.eventually (valueEqZero_401 (V := V) hy (fun x a z b => by
      show ad D.L ℝ (ad D.L ℝ x *ᵥ z) ∈ nonUnitalSubalgebra _ _
      rw [mulIdentity_3]; exact sub_mem ((nonUnitalSubalgebra (idealEqFinrank ℝ π) 0).mul_mem' a b) ((nonUnitalSubalgebra (idealEqFinrank ℝ π) 0).mul_mem' b a)) _ univ_mem)).and
      ((k1Impl.tendsto' y y ty).eventually (matrixPosDef_4 (connectedComponentIn_subset _ _ hy))))
    (((k2Impl.const_mul (b ^ 4)).eventually (gt_mem_nhds ((mul_zero _).trans_lt (pow_pos (tendstoGtAtTop (l := l)) 3)))).and
      ((k2Impl.const_mul b).eventually (gt_mem_nhds ((mul_zero _).trans_lt e))))
  simp only [charZeroSubmoduleGt] at matrixAddBoundGt pd
  obtain ⟨v, ⟨hvImpl, ev⟩, natDegreeBound⟩ := mulVecLinLeNorm measureInProof_2 ⟨_, rfl⟩ pderivGt.lieSub b1Impl sumLeMul (fun x m z m' => ((h x m.1).2 m.2).2 z m'.1 m'.2) dec d1.le
  obtain ⟨v', lieLeNorm, -⟩ := mulEqNorm_2 hvImpl
  have avImpl := subIffNonUnitalAlgebra hvImpl fun x m => pderivGt.linearIndependentAdjoin (pderivGt.zModIff.1 m)
  have singleInProof_2 := mul_eq_one_comm.1 lieLeNorm
  have oneLtValuation := hΘ ▸ polynomialMvPolynomial ℚ _ _ r (detNeZero D.mem) t
  have mulLeCast : ∀ z, idealEqFinrank ℚ_[l] π *ᵥ z = z → (ad D.L ℚ_[l] fun i => ((Θ *ᵥ t) i : ℚ_[l])) *ᵥ z = 0 →
      ∃ u ∈ LinearMap.range (idealEqFinrank ℚ_[l] π).mulVecLin ⊓ kroneckerMapEqTrace D.L a, v *ᵥ u = z := fun z m hz => ev.ge ⟨pderivGt.zModIff.2 m, by
    rwa [← pderivGt.act' (by rw [← charZeroGt, ← map_mul, oneLtValuation, map_mul]) m, charZeroSubmoduleGt, mulVec_mulVec, hΘ, mul_add, ← mul_assoc, r.o, zero_mul, add_zero,
      r.id, ← charZeroSubmoduleGt] at hz⟩
  obtain ⟨τ, extRat, j, w, j0Impl, subringInProof_25, mulIdentity_9, hPowIdentity_20⟩ := normEqPow_6 r mk M0 c hx oneLtValuation casesZero.1 matrixAddBoundGt pd (s := v * s * v') (s' := v * s' * v')
    (by rw [mul_assoc, mul_assoc v s', ← mul_assoc v', singleInProof_2, one_mul, mul_assoc, ← mul_assoc s, i, one_mul, lieLeNorm])
    ((avImpl.mul as).mul (avImpl.fderivIdentity lieLeNorm)) (fun z m hz => by
      obtain ⟨u, mu, rfl⟩ := mulLeCast z m hz
      refine ⟨by rw [mulVec_mulVec, mul_assoc, singleInProof_2, mul_one, ← mulVec_mulVec, ((h u mu.1).2 mu.2).1], fun z' m' hz' => ?_⟩
      obtain ⟨u', mu', rfl⟩ := mulLeCast z' m' hz'
      rw [← hvImpl.1.colIdentity, ((h u mu.1).2 mu.2).2 u' mu'.1 mu'.2, mulVec_zero]) e
  exact ⟨τ, extRat, j, v, v', w, j0Impl, lieLeNorm, avImpl, natDegreeBound.trans_lt d2, subringInProof_25, mulIdentity_9, by rw [hPowIdentity_20, powIdentity_30 lieLeNorm singleInProof_2]⟩

omit [Fact l.Prime] in
theorem submoduleIff_67 {K : Type} [Field K] [CharZero K] {U : CoeffConstantZeroCondition D.n} (h : ∀ x, x ∈ U ↔ π *ᵥ x = x) {z : MatrixMvPolynomialCondition D.n K} :
    z ∈ Submodule.span K ((fun (x : MatrixMvPolynomialCondition D.n ℚ) i => (x i : K)) '' (U : Set _)) ↔ idealEqFinrank K π *ᵥ z = z :=
  ⟨fun m => (Submodule.span_le (p := LinearMap.eqLocus (idealEqFinrank K π).mulVecLin LinearMap.id)).2 (by
    rintro _ ⟨x, m, rfl⟩; exact (charZeroSubmoduleGt π x).trans (by rw [(h x).1 m]; rfl)) m,
    fun e => submoduleIff_3.2 fun φ => (h _).2 (by rw [← mulVecDotProductEq_16, e])⟩

omit [Fact l.Prime] in
theorem outPrime_23 (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (valuationLePow : ValuationPrimesCenCondition) (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) : PrimeValuationPrimesCondition := by
  intro D U y l _ M Z₀ ht M0 c mZ isNilpotentInProof_26 ε₀ e₀
  have p0 := (Fact.out : l.Prime).pos
  obtain ⟨π, π', r, mU, maxInProof_6⟩ := monicEqZero_5 addBound_3 dimInProof_2 ht
  have pderivGt := r.map ℚ_[l]
  have ny := (r.map ℝ).inlEqMvPolynomial (detNeZero D.mem) (y := y) fun x => (submoduleIff_67 mU).1 (wMembership ht.1.2.2 _ ((submoduleIff_67 mU).2 ((r.map ℝ).pp x)))
  obtain ⟨C, hC⟩ : ∃ C : Submonoid (FlipCondition D.n ℚ_[l]), ∀ g, g ∈ C ↔
      g ∈ closure (idealMvPolynomial D.L (idealEqFinrank ℚ_[l] π) (idealEqFinrank ℚ_[l] π') (detNeAlgebraMap l D M) : Set (FlipCondition D.n ℚ_[l])) :=
    ⟨(idealMvPolynomial D.L _ _ (detNeAlgebraMap l D M)).topologicalClosure, fun _ => Iff.rfl⟩
  obtain ⟨ε, e, e1, subgroupFgIff⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, CharZeroDetCondition D.L (idealEqFinrank ℚ_[l] π) (idealEqFinrank ℚ_[l] π') g → ‖g - 1‖ < ε → g ∈ C := by
    obtain ⟨ε, e, H⟩ := subMembershipStrictBound (l := l) r M0 fun x m => valuationLePow D U y π π' ht r mU maxInProof_6 x ((mU x).2 m)
    refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 (Metric.mem_closure_iff.2 fun ε' e' => ?_)⟩
    obtain ⟨g', ⟨_, ⟨γ, m, rfl⟩, k⟩, d'⟩ := H g a (d.le.trans (min_le_left _ _)) ε' e'
    exact ⟨g', ⟨_, ⟨_, subfieldMembership p0 m, (E.ContinuousOnPiNormIntLeOneTheory.mapMatrixIdentity_9 γ).symm⟩, k⟩, by rwa [dist_comm, dist_eq_norm]⟩
  have hMulEqNorm : ∀ g g', CharZeroDetCondition D.L (idealEqFinrank ℚ_[l] π) (idealEqFinrank ℚ_[l] π') g → ‖g - 1‖ < ε → g * g' = 1 → g' ∈ C := fun g g' a d i => by
    obtain ⟨_, i', -, n'⟩ := unfoldInl (d.trans_le e1)
    rw [← left_inv_eq_right_inv (mul_eq_one_comm.1 i) i'] at n'
    refine subgroupFgIff g' (a.fderivIdentity i) ?_
    rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
    exact (finrankEqProd n' _).trans_lt d
  have main : ∀ Z, idealEqFinrank ℚ_[l] π *ᵥ Z = Z → IsNilpotent (ad D.L ℚ_[l] Z) → IsNilpotent.exp (ad D.L ℚ_[l] Z) ∈ C := fun Z mZ nil => by
    obtain ⟨h, li, t, hZImpl⟩ := addLeSubmodule D.mem pderivGt mZ nil
    obtain ⟨a, measureInProof_2, ha⟩ := existsLetILieSubalgebra pderivGt.lieSub (fun y m k => yEqZero_7 (detNeZero D.mem) fun x => by
      rw [← pderivGt.zModIff.1 m, ← pderivGt.lamNeZero_2, traceIdentityTraceMulCommEq]; exact k _ ⟨_, rfl⟩) (h := idealEqFinrank ℚ_[l] π *ᵥ h) ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := (evalEqZero_8 (l := l) ‖a‖ one_pos).exists
    have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k analyticAtInProof
    have mulIdentity_5 : ∀ (j : ℕ) b, idealEqFinrank ℚ_[l] π *ᵥ b = b → ad D.L ℚ_[l] (idealEqFinrank ℚ_[l] π *ᵥ h) ^ j *ᵥ b = ad D.L ℚ_[l] h ^ j *ᵥ b := fun j => by
      induction j with
      | zero => simp
      | succ j ih => intro b m; rw [pow_succ, pow_succ, ← mulVec_mulVec, ← mulVec_mulVec, pderivGt.act' li.1 m, ih _ (pderivGt.colIdentity li.1 m)]
    have auImpl : ∀ (s : FlipCondition D.n ℚ_[l]) (u : ℚ_[l]), MvPolynomialIsHomogeneousCondition D.L s → (∀ k, ∀ w ∈ submoduleInProof_3 (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
        CharZeroDetCondition D.L (idealEqFinrank ℚ_[l] π) (idealEqFinrank ℚ_[l] π') s := fun s u as hs => ⟨as, bEqC t fun k w m => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hs k w m, mulVec_smul]
      exact hs k _ (addLeN.2 (by rw [mulVec_mulVec, li.1, ← mulVec_mulVec, addLeN.1 m, mulVec_smul])), ext_iff_mulVec.2 fun x => by
      rw [← mulVec_mulVec, hs 0 _ (addLeN.2 (by rw [mulVec_mulVec, li.2]; simp)), zpow_zero, one_smul]⟩
    obtain ⟨s, as, hs⟩ := submoduleEqPow t (analyticAtInProof (l := l))
    obtain ⟨s', cardGtFactorialBound, hs'⟩ := submoduleEqPow t (inv_ne_zero (analyticAtInProof (l := l)))
    have i : s * s' = 1 := bEqC t fun k w m => by
      rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ analyticAtInProof, _root_.one_zpow,
        one_smul, one_mulVec]
    have finrankEqSubmodule : ∀ (s s' : FlipCondition D.n ℚ_[l]) (u : ℚ_[l]), s * s' = 1 → MvPolynomialIsHomogeneousCondition D.L s → (∀ k, ∀ w ∈ submoduleInProof_3 (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
        ∃ j, 0 < j ∧ s ^ j ∈ C := fun s s' u i as hs => by
      obtain ⟨τ, m, j, v, v', w, j0Impl, lieLeNorm, avImpl, natDegreeBound, subringInProof_25, mulIdentity_9, e2⟩ := mulEqNorm_4 r (R.castRingHomIdentity fractionRingAlgebraMap l2Impl _) M0 c ht.1.1 ny i (auImpl s u as hs)
        (Submodule.smul_mem _ ((l : ℚ_[l]) ^ k) measureInProof_2) (by rw [norm_smul, norm_pow]; exact hk.le) (fun b submoduleInProof_8 => by
          simp only [matrixMapSmulEq, smul_mulVec, mulVec_smul, smul_eq_zero_iff_right t0]
          refine ⟨(ha b submoduleInProof_8).1, fun z => ⟨?_, ((ha b submoduleInProof_8).2 z).2⟩⟩
          obtain ⟨j, hj⟩ := ((ha b submoduleInProof_8).2 z).1
          rw [hs 0 b (bMemSubmodule t j (mulIdentity_5 j b (pderivGt.zModIff.1 submoduleInProof_8) ▸ hj)), zpow_zero, one_smul]) e
      obtain ⟨w', submoduleInProof_59, -⟩ := unfoldInl (mulIdentity_9.trans_le e1)
      have := C.mul_mem (hMulEqNorm v v' avImpl natDegreeBound lieLeNorm) (C.mul_mem (C.mul_mem ((hC _).2 (subset_closure ⟨_, ⟨τ, m, rfl⟩,
        e2 ▸ ((avImpl.mul ((auImpl s u as hs).pow j)).mul (avImpl.fderivIdentity lieLeNorm)).mul subringInProof_25, 1, ZcImpl.ackMembership, (mul_one _).symm⟩)) (hMulEqNorm w w' subringInProof_25 mulIdentity_9 submoduleInProof_59))
        (subgroupFgIff v avImpl natDegreeBound))
      rw [e2, mul_assoc _ w, submoduleInProof_59, mul_one, mul_assoc _ v', mul_eq_one_comm.1 lieLeNorm, mul_one, ← mul_assoc, mul_eq_one_comm.1 lieLeNorm,
        one_mul] at this
      exact ⟨j, j0Impl, this⟩
    obtain ⟨j, j0Impl, measurableGtMvPolynomial⟩ := finrankEqSubmodule s s' _ i as hs
    obtain ⟨j', hAlgebraMapNeMapNeZero_4, hMulEqOneCommHs⟩ := finrankEqSubmodule s' s _ (mul_eq_one_comm.1 i) cardGtFactorialBound hs'
    have e2 : ∀ i : ℕ, s ^ i *ᵥ Z = (l : ℚ_[l]) ^ (2 * i) • Z := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ s, ← mulVec_mulVec, hs 2 Z hZImpl, mulVec_smul, ih, smul_smul, zpow_ofNat, ← pow_add, add_comm, mul_add]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (evalEqZero_8 (l := l) ‖Z‖ (lt_min e (pow_pos (tendstoGtAtTop (l := l)) 2)))
    have d := hN (2 * (j * j' * N)) ((Nat.le_mul_of_pos_left N (mul_pos j0Impl hAlgebraMapNeMapNeZero_4)).trans (Nat.le_mul_of_pos_left _ two_pos))
    rw [← norm_pow, ← norm_smul, ← e2] at d
    obtain ⟨h1, h2, -⟩ := expEqNorm (L := D.L) (pderivGt.zModIff.2 (by rw [e2, mulVec_smul, mZ])) (d.le.trans (min_le_right _ _))
    have m1 := subgroupFgIff _ (subIffNonUnitalAlgebra h1 fun x m => pderivGt.linearIndependentAdjoin (pderivGt.zModIff.1 m)) (h2.trans_lt (d.trans_le (min_le_left _ _)))
    have ikImpl := pow_mul_pow_eq_one (j * j' * N) i
    rw [(succPowSucc as _).singleIdentity_3 ikImpl, normedSpaceEqIsNilpotent nil ikImpl] at m1
    have prodEqMul := C.pow_mem measurableGtMvPolynomial (j' * N)
    have maxLeMaxRightMap := C.pow_mem hMulEqOneCommHs (j * N)
    rw [← pow_mul, ← mul_assoc] at prodEqMul maxLeMaxRightMap
    rw [mul_comm j'] at maxLeMaxRightMap
    have := C.mul_mem maxLeMaxRightMap (C.mul_mem m1 prodEqMul)
    rwa [mul_assoc _ (s' ^ _), mul_eq_one_comm.1 ikImpl, mul_one, ← mul_assoc, mul_eq_one_comm.1 ikImpl, one_mul] at this
  obtain ⟨N, hN⟩ := (evalEqZero_8 (l := l) ‖IsNilpotent.exp (ad D.L ℚ_[l] Z₀)‖ e₀).exists
  obtain ⟨Z, rfl⟩ : ∃ Z, Z₀ = (l : ℚ_[l]) ^ N • Z := ⟨_, (smul_inv_smul₀ (pow_ne_zero N analyticAtInProof) _).symm⟩
  have nil : IsNilpotent (ad D.L ℚ_[l] Z) := by
    have := isNilpotentInProof_26.smul ((l : ℚ_[l]) ^ N)⁻¹
    rwa [matrixMapSmulEq, inv_smul_smul₀ (pow_ne_zero N analyticAtInProof)] at this
  have epImpl : ∀ m : ℕ, IsNilpotent.exp (ad D.L ℚ_[l] Z) ^ m = IsNilpotent.exp (ad D.L ℚ_[l] ((m : ℚ_[l]) • Z)) := fun m => by
    rw [matrixMapSmulEq]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Nat.cast_succ, add_smul, one_smul, IsNilpotent.exp_add_of_commute ((Commute.refl _).smul_left _)
        (nil.smul _) nil]
  rw [← Nat.cast_pow, ← epImpl] at hN ⊢
  obtain ⟨_, d, _, ⟨α, m, rfl⟩, a, ζ, z, rfl⟩ := mem_closure_iff_nhds.1 ((hC _).1 (main Z (smul_right_injective _ (pow_ne_zero N (analyticAtInProof (l := l)))
    ((mulVec_smul _ _ _).symm.trans ((submoduleIff_67 mU).1 mZ))) nil)) _ (Metric.tendsto_nhds.1 ((continuous_pow (l ^ N)).tendsto _) ε₀ e₀)
  obtain ⟨-, ζ', z', i⟩ := z.fderivIdentity
  obtain ⟨β, depInProof_7, eβ⟩ := (detNeAlgebraMap l D M).pow_mem ⟨α, m, rfl⟩ (l ^ N)
  have hAnalyticAtIdentity_4 := eβ ▸ a.pow (l ^ N)
  have inj : Function.Injective (idealEqFinrank (n := D.n) ℚ_[l]) := Matrix.map_injective Rat.cast_injective
  have b1Impl : β * π = π * β := inj (by rw [map_mul, map_mul, hAnalyticAtIdentity_4.2.1])
  have b2Impl : β * π' = π' := inj (by rw [map_mul, hAnalyticAtIdentity_4.2.2])
  obtain ⟨-, β', -, hAlgebraicIndependentEqOfComp, -⟩ := (isUnitIff p0).1 depInProof_7
  refine ⟨β, depInProof_7, fun x k => by rw [← (maxInProof_6 x).1 k, mulVec_mulVec, b2Impl], Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨x, k, rfl⟩
    exact (mU _).2 (by rw [mulVecLin_apply, mulVec_mulVec, ← b1Impl, ← mulVec_mulVec, (mU x).1 k])) (finrankIdentity_12 fun x _ k => by
      rw [← one_mulVec x, ← mul_eq_one_comm.1 hAlgebraicIndependentEqOfComp, ← mulVec_mulVec, k, mulVec_zero]), (normIff_3 e₀).1 ?_⟩
  rw [Set.mem_setOf_eq, dist_eq_norm, Commute.mul_pow (z.2.2 _ a), eβ] at d
  generalize IsNilpotent.exp (ad D.L ℚ_[l] Z) ^ l ^ N = G at d hN
  rw [show canonicalHeights_3 β - G = (idealEqFinrank ℚ_[l] β * ζ ^ l ^ N - G) * ζ' ^ l ^ N + G * (ζ' ^ l ^ N - 1) by
    rw [sub_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one, mul_sub, mul_one, sub_add_sub_cancel]; rfl]
  refine (norm_add_le_max _ _).trans_lt (max_lt ((finrankEqProd (pow_mem (S := tailGt D.n l) z'.fderivIdentity.1 _) _).trans_lt d)
    ((norm_mul_le _ _).trans_lt (lt_of_le_of_lt ?_ hN)))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((normBoundInProof_77 z'.2.1 N).trans (pow_le_pow_of_le_one tendstoGtAtTop.le residueIffSub.le N.le_succ)) (norm_nonneg _)

end PureShimura.GaloisRepresentations.A
