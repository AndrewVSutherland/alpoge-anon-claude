import P.InvariantKernelsAndNorms.WeightFiltrations.DiagonalLieSkew

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.G.I
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.U Filter Topology
open W (subgroupInProof_4 idealEqLog IsStarProjectionCondition)
open NormedSpace (exp)
open N.endInProof (mvPolynomialIff matrixGtEval inlInProof)
open scoped N.endInProof
open Complex hiding exp
theorem oneIdentity_110 (cn : BasisAevalIdentityCondition) {D : Dt} : cardEqT D D.y₀ = 1 := by rw [cardEqT, A.castGtEqOne_2 cn P.mvPolynomialEqSum, norm_one]
theorem matrixZModIdentity_53 (cn : BasisAevalIdentityCondition) {D : Dt} {g u} (a : StarCastGtCondition D g) (m : u ∈ D.X) : InvariantKernel.matrixZMod D (g *ᵥ u) (g *ᵥ D.y₀) = cardEqT D u := by
  have k := congrArg norm (A.castGtIdentity_6 a m P.mvPolynomialEqSum)
  have k1Impl := A.mvPolynomialIdentity_37 a m
  have k2Impl := A.mvPolynomialIdentity_37 a P.mvPolynomialEqSum
  rw [A.castGtEqOne_2 cn m, norm_mul, norm_mul, norm_star, norm_one] at k
  rw [oneIdentity_110 cn] at k2Impl
  rw [InvariantKernel.matrixZMod, div_eq_iff (pow_ne_zero _ fun z => by simp [z] at k), ← k1Impl]
  generalize ‖D.castGt _ (g *ᵥ u)‖ = j, ‖mvPolynomialInProof_22 D g u‖ = a, ‖mvPolynomialInProof_22 D g D.y₀‖ = b, cardEqT D (g *ᵥ u) = p, cardEqT D (g *ᵥ D.y₀) = q at k k2Impl ⊢
  linear_combination (-p * q * (j * a * b + 1)) * k + p * j ^ 2 * a ^ 2 * k2Impl

theorem centerInvariant (hc : Lie.PtsBijOnCondition) (coe : Lie.TailGtPolynomialCondition) (aut : N.SubfieldCountableCondition) (cone : BasisAevalIdentityCondition) (D : Dt) (b : D.IsCompactIndLinearIndependentYData) (x h : MatrixMvPolynomialCondition D.n ℝ)
    (hP : MemTriSubalgebraGtAtTopData b x h) : ∃ (g : FlipCondition D.n ℂ) (N : ℕ), N ≤ D.n ∧ (∀ z, D.natDegreeNeEval_2 D.y₀ * g * D.e2 (b.subringExt z) = D.natDegreeNeEval_2 D.y₀ * g) ∧
      ‖D.castGt g x‖ ^ 2 = cardEqT D x ∧ ∀ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ),
      (∀ e : Fin b.m × MatrixMvPolynomialCondition D.n ℤ, W * polynomialMvPolynomial_6 D.L (Fin N) ℤ (b.N e.1) e.2 = 0) → Function.Injective (W.map (Int.castRingHom ℂ)).vecMul →
      (∀ w, (∀ e : Fin b.m × MatrixMvPolynomialCondition D.n ℤ, w ᵥ* (polynomialMvPolynomial_6 D.L (Fin N) ℤ (b.N e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ)) → d ≠ 0 ∧ W.map (Int.castRingHom ℝ) ∈ submoduleMatrix_50 h (Fin d) (Fin N) ∧
      (∀ m m' (s : ℂ), W.map (Int.castRingHom ℂ) * matrixZMod (Fin N) m = s • (W.map (Int.castRingHom ℂ) * matrixZMod (Fin N) m') →
        ∀ y, D.castGt (g * m) y = s * D.castGt (g * m') y) ∧
      ∀ y ∈ D.X, ∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → ∃ (σ : ℝ) (p k : FlipCondition D.n ℝ) (R : Matrix (Fin d) (Fin d) ℂ), 0 < σ ∧ StarCastGtCondition D p ∧
        StarCastGtCondition D k ∧ k *ᵥ y = x ∧ R.det ^ 2 = 1 ∧
        (W * matrixZMod (Fin N) γ.1).map (Int.castRingHom ℝ) = σ • (W.map (Int.castRingHom ℝ) * matrixZMod (Fin N) p) ∧
        (W * matrixZMod (Fin N) γ.1).map (Int.castRingHom ℂ) = (σ : ℂ) • (R * (W.map (Int.castRingHom ℝ) * matrixZMod (Fin N) k).map ofRealHom) ∧
        ‖D.castGt (g * adjoinEqA D γ) y‖ ^ 2 * InvariantKernel.matrixZMod D (p *ᵥ y) x = σ ^ 2 * cardEqT D y := by
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hx : x ∈ pts D.L := connectedComponentIn_subset _ _ hP.mem.1
  have t : ConstVarSaturationData D.L x h := ⟨hx, by
    obtain ⟨v, rfl⟩ := hP.mem.2
    rw [mulVecLin_apply, mulVec_mulVec, matrixIdentity_213 hx.1, neg_mulVec], hP.triImpl, hP.subalgebraGt⟩
  have hX := (coe D x hP.mem.1).1
  have hexpImpl : ∀ x ∈ pts D.L, ∀ y ∈ hermitianDomain D.L x, ∃ Y, matrixInProof_21 D.L x *ᵥ Y = -Y ∧ y = exp (ad D.L ℝ Y) *ᵥ x := fun x hx y hy => by
    obtain ⟨Y, h1, -, h2⟩ := (hc _ D.L x hx).2.2.2.2.2.1 y hy
    have h3 : (1 + ad D.L ℝ x ^ 2) *ᵥ Y = 0 := h1
    rw [add_mulVec, one_mulVec] at h3
    refine ⟨Y, ?_, h2⟩
    rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec]
    linear_combination (norm := module) (2 : ℝ) • h3
  obtain ⟨g₀, g₁, tendstoGtAtTop, r1, hPermIdentity, e0⟩ : ∃ g₀ g₁, StarCastGtCondition D g₀ ∧ StarCastGtCondition D g₁ ∧ g₀ * g₁ = 1 ∧ g₀ *ᵥ x = D.y₀ := by
    obtain ⟨Y, -, h1⟩ := hexpImpl x hx _ (hX ▸ ho)
    exact ⟨_, _, expMembership_2 D Y, expMembership_2 D (-Y), by rw [matrixMapNegEq, expEqOne_2], h1.symm⟩
  have subNeZero := mul_eq_one_comm.1 hPermIdentity
  have e1 : g₁ *ᵥ D.y₀ = x := by rw [← e0, mulVec_mulVec, subNeZero, one_mulVec]
  obtain ⟨η, toNNRealSubmodule, n1, hNonnegativeEqMatrixSubfield, tNotMem⟩ := spanBoundLeK aut D t
  have eeImpl := mulEqOne_11 D toNNRealSubmodule
  have ee' := mul_eq_one_comm.1 eeImpl
  have hp : MvPolynomialIsHomogeneousCondition D.L (D.e2 η) := ((aut D).1 η toNNRealSubmodule).2
  obtain ⟨T, hT⟩ : ∃ T, T = D.e2 η *ᵥ comapIdentity x := ⟨_, rfl⟩
  rw [← hT] at tNotMem
  have gam_2 : ad D.L ℂ T ^ 3 = -ad D.L ℂ T := by
    rw [hT, hp.singleIdentity_3 eeImpl, ← neg_mul, ← mul_neg, ← comapIdentityIdentity hx]
    simp only [pow_three, mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), ee', one_mul]
  have hE : D.natDegreeNeEval_2 D.y₀ * D.natDegreeNeEval_2 D.y₀ = D.natDegreeNeEval_2 D.y₀ := mulEqW I_sq (mulIdentity_443 (comapIdentityIdentity D.mem) I_sq).2
  obtain ⟨N, A, B, hBA, hAB, hdetImpl⟩ := mulEqDet_3 _ hE
  obtain ⟨G, hG⟩ : ∃ G : FlipCondition D.n ℂ, G = g₀.map ofRealHom * D.e2 (-η) := ⟨_, rfl⟩
  have hDLeG : D.e2 η * g₁.map ofRealHom * G = 1 := by rw [hG, mul_assoc, ← mul_assoc _ _ (D.e2 _), continuousAtGtOfReal subNeZero, one_mul, eeImpl]
  have errInProof_16 : G * inlGtInr I (ad D.L ℂ T) = D.natDegreeNeEval_2 D.y₀ * G := by
    rw [hG, mulIdentity_712 ((ofRealHomInProof tendstoGtAtTop.1.2).mul (hp.fderivIdentity eeImpl)), ← mulVec_mulVec, hT, mulVec_mulVec (comapIdentity x), ee', one_mulVec,
      show g₀.map ofRealHom *ᵥ comapIdentity x = _ from (comapIdentityEqOfReal _ _).symm, e0]
    rfl
  have a1 : D.e2 η * g₁.map ofRealHom * B * (A * G) = inlGtInr I (ad D.L ℂ T) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBA, ← errInProof_16, ← mul_assoc, hDLeG, one_mul]
  have a2 : A * G * inlGtInr I (ad D.L ℂ T) = A * G := by
    rw [Matrix.mul_assoc, errInProof_16, ← hBA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  have hCastGtEqMatrixZMod : ∀ m y, D.castGt (G * m) y = (singleMemSubmodule (A * G) ᵥ* matrixZMod (Fin N) m ᵥ* matrixZMod (Fin N) (D.e2 (D.co D.y₀ y) * B)) id := fun m y => by
    rw [matrixZModEqMul_3, matrixZModEqMul_3, Dt.castGt, mul_assoc (D.natDegreeNeEval_2 _), hdetImpl]
    simp only [singleMemSubmodule, submatrix_id_id, Matrix.mul_assoc]
  have hN : ∀ j, Int.castRingHom ℝ ∘ b.N j = isAdicCompleteIdeal (zeroLocusGt (b.N j)) ∧
      Int.castRingHom ℂ ∘ b.N j = comapIdentity (isAdicCompleteIdeal (zeroLocusGt (b.N j))) ∧ isAdicCompleteIdeal (zeroLocusGt (b.N j)) ∈ submoduleInProof_3 D.L h 1 := fun j =>
    ⟨funext fun i => by simp [isAdicCompleteIdeal, zeroLocusGt], funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt],
      addLeN.2 (((hP.top _).2 (Submodule.subset_span ⟨j, rfl⟩)).trans (one_smul _ _).symm)⟩
  have hU : ∀ u, ad D.L ℂ T *ᵥ u = -I • u → ad D.L ℂ T * ad D.L ℂ u - ad D.L ℂ u * ad D.L ℂ T = -I • ad D.L ℂ u :=
    fun u hu => by rw [← mulIdentity_3, hu, matrixMapSmulEq]
  have hj : ∀ e k : FlipCondition D.n ℝ, e.map ofRealHom * D.e2 (-η) = D.e2 (-η) * e.map ofRealHom → StarCastGtCondition D k → k *ᵥ D.y₀ = D.y₀ →
      D.castGt (G * (e * (g₁ * k)).map ofRealHom) D.y₀ = D.castGt ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀ := fun e k c2 rk hk => by
    have h4 : D.e2 (D.co D.y₀ D.y₀) = 1 := by
      simp only [Dt.co, Dt.pm, Dt.ofRealIdentity_2, smul_mulVec, sub_mulVec, sq, ← mulVec_mulVec, valueEqZero_5, mulVec_zero, smul_zero,
        sub_zero, Dt.e2, valueEqZero, mul_zero, add_zero]
    have h5 : (g₁ * k).map ofRealHom * D.natDegreeNeEval_2 D.y₀ = D.natDegreeNeEval_2 x * (g₁ * k).map ofRealHom := by
      have := mulIdentity_712 (ofRealHomInProof (StarCastGtCondition.mul r1 rk).1.2) I (comapIdentity D.y₀)
      rwa [show (g₁ * k).map ofRealHom *ᵥ comapIdentity D.y₀ = _ from (comapIdentityEqOfReal _ _).symm, ← mulVec_mulVec, hk, e1] at this
    unfold Dt.castGt
    rw [h4, hG, Matrix.map_mul (L := g₀), Matrix.map_mul (L := e)]
    simp only [mul_one, mul_assoc, h5]
    rw [← mul_assoc (D.e2 _), ← c2, mul_assoc, ← mul_assoc (D.e2 _), n1]
  refine ⟨G, N, by simpa [hAB] using (rank_mul_le_left A B).trans A.rank_le_width, fun z => ?_, ?_, fun d W hPolynomialGtAlgebraMap coeffReverse hWs => ?_⟩
  · have h1 := (mulIdentity_440 gam_2 (by rw [neg_sq, I_sq]) (hU (b.subringExt z) (by
      rw [Dt.IsCompactIndLinearIndependentYData.subringExt, mulVec_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [mulVec_smul, show (fun i => (b.N j i : ℂ)) = _ from (hN j).2.1, tNotMem _ (hN j).2.2, smul_comm]))).2
    rw [neg_neg] at h1
    rw [← errInProof_16, mul_assoc, Dt.e2, mul_add (inlGtInr _ _), mul_add (inlGtInr _ _), mul_one, sq, mul_smul_comm, ← mul_assoc (inlGtInr _ _), h1]
    simp
  · have aevalMemSubmodule : StarCastGtCondition D 1 := hPermIdentity ▸ StarCastGtCondition.mul tendstoGtAtTop r1
    have h1 := hj 1 1 (by simp) aevalMemSubmodule (one_mulVec _)
    obtain ⟨h2, h3⟩ := StarCastGtCondition.idealEqLog cone r1
    have h4 := (StarCastGtCondition.idealEqLog cone aevalMemSubmodule).1
    rw [one_mul, mul_one, hPermIdentity, h3] at h1
    rw [← h1, one_mulVec, oneIdentity_110 cone, norm_mul, e1] at h4
    rw [e1, oneIdentity_110 cone] at h2
    linear_combination cardEqT D x * h4 - ‖D.castGt G x‖ ^ 2 * h2
  have extInProof_6 : ∀ (R : Type) [CommRing R] j z, W.map (Int.castRingHom R) * polynomialMvPolynomial_6 D.L (Fin N) R (Int.castRingHom R ∘ b.N j) z = 0 :=
    fun R _ j => mulEqZero_29 fun i => by
      have := congrArg (·.map (Int.castRingHom R)) (hPolynomialGtAlgebraMap (j, Pi.single i 1))
      simp only [Matrix.map_mul, ringHomMapMulVecEq_2, Matrix.map_zero _ (map_zero _)] at this
      rwa [show Int.castRingHom R ∘ Pi.single i 1 = Pi.single i 1 from funext fun k => by simp [Pi.single_apply]] at this
  obtain ⟨τ, hτ⟩ := hWs (singleMemSubmodule (A * G)) fun e => by
    have h1 := tNotMem _ (hN e.1).2.2
    rw [ringHomMapMulVecEq_2, (hN e.1).2.1]
    generalize Int.castRingHom ℂ ∘ e.2 = z
    generalize comapIdentity _ = u at h1 ⊢
    have h2 := mulIdentity_379 gam_2 (hU u h1) (submoduleCompletionSubring gam_2 z) (powEqMul_13 gam_2 z)
    rw [← mulIdentity_3] at h2
    have h3 := matrixEqTrace_4 (A := A * G) (x := ad D.L ℂ (ad D.L ℂ u *ᵥ z))
      (C := A * G * ad D.L ℂ (ad D.L ℂ u *ᵥ z) * (D.e2 η * g₁.map ofRealHom * B)) (by
        rw [Matrix.mul_assoc _ _ (A * G), a1, ← a2, Matrix.mul_assoc (A * G), Matrix.mul_assoc (A * G), ← h2])
    rw [trace_mul_comm, ← Matrix.mul_assoc, a1] at h3
    rw [polynomialMvPolynomial_6, LinearMap.mk₂_apply, vecMul_add, vecMul_smul, vecMul_smul, h3, vecMul_one, smul_smul, ← add_smul,
      traceEqZero_6 hx h1, zero_smul]
  set TwoNegCondition := W.map (Int.castRingHom ℂ) with hWcImpl
  set submoduleInProof_53 := W.map (Int.castRingHom ℝ) with hWr
  have hcrImpl : ∀ {p q : Type} (M : Matrix p q ℤ), (M.map (Int.castRingHom ℝ)).map ofRealHom = M.map (Int.castRingHom ℂ) :=
    fun M => Matrix.ext fun _ _ => ofReal_intCast _
  have rep : ∀ p p' : FlipCondition D.n ℂ, MvPolynomialIsHomogeneousCondition D.L p → p * p' = 1 → (∀ u ∈ submoduleInProof_3 D.L h 1, ∃ s : ℂ, p *ᵥ comapIdentity u = s • comapIdentity u) →
      ∃ R : Matrix (Fin d) (Fin d) ℂ, TwoNegCondition * matrixZMod (Fin N) p = R * TwoNegCondition := fun p p' h1 h2 h3 => by
    choose R hR using fun k => hWs ((TwoNegCondition * matrixZMod (Fin N) p) k) fun e => by
      obtain ⟨s, hs⟩ := h3 _ (hN e.1).2.2
      refine congrFun (?_ : TwoNegCondition * matrixZMod (Fin N) p * (polynomialMvPolynomial_6 D.L (Fin N) ℤ (b.N e.1) e.2).map (Int.castRingHom ℂ) = 0) k
      rw [ringHomMapMulVecEq_2, Matrix.mul_assoc, matrixZModIdentity_22 h1 h2, (hN _).2.1, hs, map_smul, LinearMap.smul_apply, ← (hN _).2.1,
        ← Matrix.mul_assoc, Matrix.mul_smul, extInProof_6, smul_zero, Matrix.zero_mul]
    exact ⟨of R, funext hR⟩
  have iffSubmoduleSpan_2 : ∀ (p : FlipCondition D.n ℂ) (R : Matrix (Fin d) (Fin d) ℂ), p * p = 1 → TwoNegCondition * matrixZMod (Fin N) p = R * TwoNegCondition → R.det ^ 2 = 1 :=
    fun p R h1 h2 => by
      have h3 : R * R * TwoNegCondition = (1 : Matrix (Fin d) (Fin d) ℂ) * TwoNegCondition := by
        rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, ← matrixZModIdentity_3, h1, matrixZModEqOne_2, Matrix.mul_one,
          Matrix.one_mul]
      rw [sq, ← det_mul, show R * R = 1 from funext fun k => coeffReverse (congrFun h3 k), det_one]
  have hK : submoduleInProof_53 ∈ submoduleMatrix_50 h (Fin d) (Fin N) := fun u hu z => by
    obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((hP.top u).1 ((addLeN.1 hu).trans (one_smul _ _)))
    rw [map_sum, LinearMap.sum_apply, Matrix.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, LinearMap.smul_apply, Matrix.mul_smul, ← (hN j).1, extInProof_6, smul_zero]
  have aevalIffEqArithmeticAction : ∀ v ∈ zzImpl D.L h, ∃ σ : ℝ, 0 < σ ∧ submoduleInProof_53 * matrixZMod (Fin N) (exp (ad D.L ℝ v)) = σ • submoduleInProof_53 := fun v hvImpl =>
    (submoduleMatrixIdentity hvImpl).elim fun c h1 => ⟨_, Real.exp_pos c, funext fun k => matrixZModEqExp (congrFun (h1 _ hK) k)⟩
  have j1Impl : ∀ m m' (s : ℂ), TwoNegCondition * matrixZMod (Fin N) m = s • (TwoNegCondition * matrixZMod (Fin N) m') → ∀ y, D.castGt (G * m) y = s * D.castGt (G * m') y :=
    fun m m' s e y => by rw [hCastGtEqMatrixZMod, hCastGtEqMatrixZMod, hτ, vecMul_vecMul τ, vecMul_vecMul τ TwoNegCondition, e, vecMul_smul, smul_vecMul]; rfl
  obtain ⟨adjoinRange_35, hPowBound_113⟩ := rep _ _ (matrixInProof_71 gam_2) (matrixEqOne_6 gam_2) fun u hu => ⟨-1, by
    rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, tNotMem u hu, mulVec_smul, tNotMem u hu]
    linear_combination (norm := module) (2 * I_sq) • comapIdentity u⟩
  refine ⟨?_, hK, j1Impl, fun y hy γ hγ => ?_⟩
  · rintro rfl
    have := congrFun (matrixZModEqMul_3 (A * G) (D.e2 η * g₁.map ofRealHom * B)) id
    rw [hτ, Matrix.mul_assoc A, ← Matrix.mul_assoc G, mul_eq_one_comm.1 hDLeG, Matrix.one_mul, hAB] at this
    simp [singleMemSubmodule, vecMul, dotProduct] at this
  obtain ⟨q, aevalIff_2, hq⟩ : ∃ q, StarCastGtCondition D q ∧ q *ᵥ D.y₀ = y := (hexpImpl _ D.mem y hy).elim fun Y h1 => ⟨_, expMembership_2 D Y, h1.2.symm⟩
  have hCastRingHomEqCone : StarCastGtCondition D (γ.1.map (Int.castRingHom ℝ)) := (cone D).2.2.1 γ hγ
  obtain ⟨v1, m1, v2, prodEqMul, v3, maxLeMaxRightMap, Y, y1Impl, y2, hRLeY, maxInProof, ofRealInv⟩ := t.matrixEqSubmodule (hexpImpl x hx) (hX ▸ hCastRingHomEqCone.2 y hy)
  obtain ⟨z, σ, algebraMapEqSingle, hσ, hz, ofRealInv⟩ : ∃ z, ∃ σ : ℝ, StarCastGtCondition D z ∧ 0 < σ ∧ submoduleInProof_53 * matrixZMod (Fin N) z = σ • submoduleInProof_53 ∧
      γ.1.map (Int.castRingHom ℝ) *ᵥ y = (z * exp (ad D.L ℝ Y)) *ᵥ x := by
    obtain ⟨⟨s1, p1, h1⟩, ⟨s2, p2, h2⟩, s3Impl, p3Impl, h3⟩ := And.intro (aevalIffEqArithmeticAction _ m1) (And.intro (aevalIffEqArithmeticAction _ prodEqMul) (aevalIffEqArithmeticAction _ maxLeMaxRightMap))
    exact ⟨_, s1 * s2 * s3Impl, StarCastGtCondition.mul (StarCastGtCondition.mul (expMembership_2 D v1) (expMembership_2 D v2)) (expMembership_2 D v3), by positivity, by
      simp only [matrixZModIdentity_3, ← Matrix.mul_assoc, h1, h2, h3, Matrix.smul_mul, smul_smul], ofRealInv⟩
  have re : StarCastGtCondition D (exp (ad D.L ℝ Y)) := expMembership_2 D Y
  have fx : ∀ u, ad D.L ℝ Y *ᵥ u = 0 → (exp (ad D.L ℝ Y)).map ofRealHom *ᵥ comapIdentity u = comapIdentity u := fun u hu =>
    (comapIdentityEqOfReal _ _).symm.trans (by rw [cardGtSum (by rw [hu, mulVec_zero]), hu, add_zero])
  have hFactorialIdentity_3 := matrixEqExp_2 hx y1Impl
  have condInr := expEqOne_2 (ad D.L ℝ Y)
  generalize exp (-ad D.L ℝ Y) = e' at hFactorialIdentity_3 condInr
  generalize exp (ad D.L ℝ Y) = e at *
  have cm : ∀ s : ℂ, e.map ofRealHom * D.e2 (s • η) = D.e2 (s • η) * e.map ofRealHom := fun s => by
    have h1 : Commute (e.map ofRealHom) (ad D.L ℂ (s • η)) := by
      have := ofRealHomInProof re.1.2 (s • η)
      rwa [mulVec_smul, show e.map ofRealHom *ᵥ η = η by rw [hNonnegativeEqMatrixSubfield, mulVec_add, mulVec_smul, fx _ hRLeY, fx _ maxInProof]] at this
    exact ((Commute.one_right _).add_right h1).add_right ((h1.pow_right 2).smul_right _)
  have c1 := cm 1
  have c2 := cm (-1)
  rw [one_smul] at c1
  rw [neg_one_smul] at c2
  obtain ⟨R, hR⟩ := rep _ _ (ofRealHomInProof re.1.2) (continuousAtGtOfReal condInr) fun u hu => ⟨1, by rw [fx u (y2 u hu), one_smul]⟩
  have hR2Impl : R.det ^ 2 = 1 := by
    have h1 := iffSubmoduleSpan_2 (matrixInProof_21 D.L T * e.map ofRealHom) (adjoinRange_35 * R) (by
      have h2 : matrixInProof_21 D.L (comapIdentity x) = (matrixInProof_21 D.L x).map ofRealHom := by
        rw [matrixInProof_21, matrixInProof_21, comapIdentityEqOfRealHom, two_smul, two_smul, ← RingHom.mapMatrix_apply, map_add, map_add, map_one, map_pow]
        rfl
      have h3 : matrixInProof_21 D.L x * e * (matrixInProof_21 D.L x * e) = 1 := by
        nth_rw 1 [← hFactorialIdentity_3]
        simp only [← mul_assoc, matrixEqOne_6 hx.1, one_mul]
        rw [mul_assoc e', matrixEqOne_6 hx.1, mul_one, mul_eq_one_comm.1 condInr]
      rw [hT, hp.matrixInProof_21 eeImpl, h2, mul_assoc _ (D.e2 (-η)), ← c2, ← mul_assoc _ (e.map _), mul_assoc (D.e2 η) _ (e.map _), ← Matrix.map_mul]
      simp only [mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), ee', one_mul]
      rw [← mul_assoc _ _ (D.e2 (-η)), continuousAtGtOfReal h3, one_mul, eeImpl])
      (by rw [matrixZModIdentity_3, ← Matrix.mul_assoc, hPowBound_113, Matrix.mul_assoc, hR, Matrix.mul_assoc])
    rwa [det_mul, mul_pow, iffSubmoduleSpan_2 _ _ (matrixEqOne_6 gam_2) hPowBound_113, one_mul] at h1
  have hOfRealHom_2 := StarCastGtCondition.mul algebraMapEqSingle re
  obtain ⟨k, rk, hk, eγ⟩ : ∃ k, StarCastGtCondition D k ∧ k *ᵥ D.y₀ = D.y₀ ∧ γ.1.map (Int.castRingHom ℝ) * q = z * (e * (g₁ * k)) :=
    ⟨_, StarCastGtCondition.mul tendstoGtAtTop (StarCastGtCondition.mul ((cone D).2.1 _ hOfRealHom_2).1 (StarCastGtCondition.mul hCastRingHomEqCone aevalIff_2)), by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hq, ofRealInv, mulVec_mulVec x, nonsing_inv_mul _ hOfRealHom_2.1.1,
        one_mulVec, e0], by rw [← mul_assoc g₁, subNeZero, one_mul, ← mul_assoc z, mul_nonsing_inv_cancel_left _ _ hOfRealHom_2.1.1]⟩
  have residueEqZero := StarCastGtCondition.mul tendstoGtAtTop (StarCastGtCondition.mul re (StarCastGtCondition.mul r1 rk))
  have h1 : (W * matrixZMod (Fin N) γ.1).map (Int.castRingHom ℝ) = σ • (submoduleInProof_53 * matrixZMod (Fin N) e * matrixZMod (Fin N) (g₁ * k * q⁻¹)) := by
    rw [Matrix.map_mul, aevalIdentity_31, ← mul_nonsing_inv_cancel_right q (γ.1.map _) aevalIff_2.1.1, eγ, mul_assoc, mul_assoc e, matrixZModIdentity_3,
      matrixZModIdentity_3, ← Matrix.mul_assoc, ← hWr, hz, Matrix.smul_mul, Matrix.mul_assoc submoduleInProof_53]
  have smImpl : ∀ {p q : Type} (M : Matrix p q ℝ), (σ • M).map ofRealHom = (σ : ℂ) • M.map ofRealHom :=
    fun M => Matrix.ext fun _ _ => ofReal_mul _ _
  have submoduleMatrix_20 := ((cone D).2.1 _ aevalIff_2).1
  have qy : q⁻¹ *ᵥ y = D.y₀ := by rw [← hq, mulVec_mulVec, nonsing_inv_mul _ aevalIff_2.1.1, one_mulVec]
  refine ⟨σ, _, _, R, hσ, StarCastGtCondition.mul (StarCastGtCondition.mul r1 residueEqZero) submoduleMatrix_20, StarCastGtCondition.mul (StarCastGtCondition.mul r1 rk) submoduleMatrix_20, by
    rw [← mulVec_mulVec, ← mulVec_mulVec, qy, hk, e1], hR2Impl, ?_, ?_, ?_⟩
  · rw [h1, ← mul_assoc g₁, subNeZero, one_mul, mul_assoc e, matrixZModIdentity_3 e, Matrix.mul_assoc]
  · rw [← hcrImpl, h1, smImpl, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hcrImpl, aevalIdentity_31 _ e, hR, Matrix.mul_assoc R]
  rw [← mulVec_mulVec, ← mulVec_mulVec, qy, show InvariantKernel.matrixZMod D _ x = _ from e1 ▸ matrixZModIdentity_53 cone r1 (residueEqZero.2 _ ho)]
  have h2 : D.castGt (G * (z.map ofRealHom * (e * (g₁ * k)).map ofRealHom)) D.y₀ =
      σ * D.castGt ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀ := by
    have h3 := congrArg (·.map ofRealHom) hz
    simp only [Matrix.map_mul, aevalIdentity_31, smImpl, hWr, hcrImpl] at h3
    rw [j1Impl _ ((e * (g₁ * k)).map ofRealHom) σ (by rw [matrixZModIdentity_3, ← Matrix.mul_assoc, h3, Matrix.smul_mul]), hj e k c2 rk hk]
  obtain ⟨h3, h4⟩ := StarCastGtCondition.idealEqLog cone aevalIff_2
  have h5 := (StarCastGtCondition.idealEqLog cone residueEqZero).1
  have h6Impl := congrArg norm (h4 (G * adjoinEqA D γ))
  rw [hq] at h3 h6Impl
  rw [mul_assoc, show adjoinEqA D γ = _ from (hcrImpl γ.1).symm, ← Matrix.map_mul, eγ, Matrix.map_mul, h2, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hσ.le, hcrImpl] at h6Impl
  obtain ⟨C, c, h7, -⟩ := (cone D).2.2.2.2
  refine mul_right_cancel₀ (h7 _ ho).1.ne' ?_
  change _ = ‖D.castGt (G * adjoinEqA D γ) y‖ * _ at h6Impl
  generalize ‖D.castGt (G * adjoinEqA D γ) y‖ = j at *
  generalize ‖D.castGt (q.map ofRealHom) D.y₀‖ = matrixSubmodule_3 at *
  generalize ‖D.castGt ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀‖ = jp at *
  generalize cardEqT D ((g₀ * (e * (g₁ * k))) *ᵥ D.y₀) = gp at *
  linear_combination (-j ^ 2 * gp) * h3 + σ ^ 2 * cardEqT D y * h5 - gp * cardEqT D y * (σ * jp + j * matrixSubmodule_3) * h6Impl

end PureShimura.AutomorphicForms.G.I
