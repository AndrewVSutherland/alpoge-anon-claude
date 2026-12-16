import P.InvariantKernelsAndNorms.WeightFiltrations.PowEqRange
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.WeightFiltrations.MatrixSubring
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
local instance (priority := 500) PureShimuraBounds.SizeBounds.localPriority_10 {Sₜ localPriority} {carrierInProof_24 : Type} {realInProof_111 : carrierInProof_24 → ℝ} {n : carrierInProof_24 → ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => delta% PureShimura.InvariantKernel.U.e2 (n deltaInProof_3)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => PureShimura.InvariantKernel.U.e2 (n deltaInProof_3)) localPriority := hEqInProof_47
local instance (priority := 500) PureShimuraBounds.SizeBounds.localPriority_6 {Sₜ localPriority} {carrierInProof_24 : Type} {realInProof_111 : carrierInProof_24 → ℝ} {n : carrierInProof_24 → ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => delta% PureShimura.InvariantKernel.U.eeImpl (n deltaInProof_3)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => PureShimura.InvariantKernel.U.eeImpl (n deltaInProof_3)) localPriority := hEqInProof_47
local instance PureShimuraBounds.SizeBounds.instSubring_19 {Sₜ localPriority} {n : ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (delta% PureShimura.InvariantKernel.U.e2 n)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (PureShimura.InvariantKernel.U.e2 n)) localPriority := hEqInProof_47
local instance PureShimuraBounds.SizeBounds.instSubring_15 {Sₜ localPriority} {n : ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (delta% PureShimura.InvariantKernel.U.eeImpl n)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (PureShimura.InvariantKernel.U.eeImpl n)) localPriority := hEqInProof_47
set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.G.I
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.U Filter Topology
open W (subgroupInProof_4 idealEqLog IsStarProjectionCondition)
open NormedSpace (exp)
open N.endInProof (mvPolynomialIff matrixGtEval inlInProof)
open scoped N.endInProof
open Complex hiding exp
open P (mvPolynomialEqSum)
open H (distBound_5 valuePos_19 canonicalHeightsMulNonneg)
variable {D : Dt} {γ : memPts D.n}
theorem subringLeMatrixZMod (withLpEqStar : FixedLocusForms.SubsemiringDepCoprimeCondition) (nu : MvPolynomialTopCondition_10) (mvPolynomialInProof_15 : MatrixSubringCondition) (algebraMapInProof_10 : MvPolynomialTopCondition_58) (smImpl : CastGtCardCondition) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 11) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 11) PureShimuraBounds.SizeBounds.subringInProof_5 fun (k : ℕ) => 0 < k ∧ ∀ D : Dt, D.n ≤ n → IsStarProjectionCondition D →
    ∃ Φ : ℕ → MatrixMvPolynomialCondition D.n ℝ → ℝ, ∀ T M y x h, subringMvPolynomial D T 1 y x h → 3 ∣ M → T ^ c ≤ M → ∃ E, D.subringInProof_4 M k E ∧
      1 ≤ 2 * (idealEqLog D k E y * √(InvariantKernel.matrixZMod D y x ^ k)) ∧ ∀ u ∈ D.X, ‖E u‖ ≤ Φ T u := by
  obtain ⟨c₁, -, algebraMapInProof_10⟩ := algebraMapInProof_10 n
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (n + 1) ^ n := ⟨_, rfl⟩
  try have hRelativeInequalityAtIdentity := PureShimuraBounds.SizeBounds.RelativeInequalityAt.eq hν
  obtain ⟨c₂, equivPerm⟩ := castRingHomBound_3 mvPolynomialInProof_15 n ν c₁
  obtain ⟨a, e, co⟩ := matrixSubring_17 nu n ν c₂
  obtain ⟨c₀, -, nu⟩ := nu n
  obtain ⟨ζ, logDetEqMax⟩ := sumLePow_17
  obtain ⟨c', hc⟩ : ∃ c', c' = (2 * (1 * n * 2 + c₀) + 2) * ((e + 1) * (ν * ν) + 1) := ⟨_, rfl⟩
  try have hRelativeInequalityAtIdentity := PureShimuraBounds.SizeBounds.RelativeInequalityAt.eq hc
  obtain ⟨m, hm⟩ : ∃ m, m = (e + 1) * (2 * (ν * ν) + (c' + 1)) := ⟨_, rfl⟩
  try have hRelativeInequalityAtIdentity := PureShimuraBounds.SizeBounds.RelativeInequalityAt.eq hm
  have m1 : 2 * (ν * ν) + (c' + 1) ≤ m := hm ▸ Nat.le_mul_of_pos_left _ e.succ_pos
  have prodEqMul : (e + 1) * (2 * (ν * ν) + 1) ≤ m := hm ▸ Nat.mul_le_mul_left _ (by omega)
  refine ⟨(a + 1 * n * 2) * m + ζ * (ν * ν) + 1 + 1, 2 * m, by omega, fun D l sp => ?_⟩
  obtain ⟨C₀, C1, constantCoeffEqAdd⟩ := oneLeNorm D
  refine ⟨fun T u => (T ^ a * ((C₀ * (1 + ‖u‖) ^ 2) ^ (1 * n)) ^ 2 / cardEqT D u) ^ m * 2 ^ (ζ * (ν * ν)), fun T M y x h S M3Impl IsLeastCondition => ?_⟩
  obtain ⟨P, -, -, -, K, -⟩ := elimEqInl S
  have hx := K.1
  have t := K.2.1
  obtain ⟨s, τ, κ, Y, isHomogeneousIdentity, mvPolynomialInProof_12, t1, t2⟩ := H.existsSubmoduleDual hx S.pt.2.2.1
  obtain ⟨b, b1Impl, b2Impl⟩ := (algebraMapInProof_10 D l T 1 y x h s τ κ one_pos S isHomogeneousIdentity).2.2.1
  obtain ⟨p1, p2⟩ := evalIffAeval one_pos S isHomogeneousIdentity
  obtain ⟨g, N, submoduleMatrix, g1, g2, grpOverEqSpan⟩ := centerInvariant lieInProof_3 lieInProof_6 H.auImpl distBound_5 D b x _ b1Impl
  have N2 := submoduleMatrix.trans l
  have l2Impl : Fintype.card (Fin N → Fin D.n) ≤ ν := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hν]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right n.succ_pos N2)
  obtain ⟨d, W, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, hValuationEqMax⟩ := equivPerm D T N _ x P b.N l N2 l2Impl K b2Impl
  obtain ⟨d0, wK, j1Impl, grpOverEqSpan⟩ := grpOverEqSpan d W submoduleExpSym submoduleInProof_20 hValuationEqMax
  have expLeNorm : Fintype.card (Fin d × (Fin N → Fin D.n)) ≤ ν * ν := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul w1Impl l2Impl
  have pt : ∀ u ∈ D.X, ∀ (F : FlipCondition D.n ℝ) (Q : memPts D.n) L ℓ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → (∀ j, 𝐐[D, u] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1) →
      MvPolynomialCardCondition_2 L ℓ → 0 ≤ ℓ → (W * matrixZMod (Fin N) γ.1).map (Int.castRingHom ℝ) * (matrixZMod (Fin N) F * L) =
        (W * matrixZMod (Fin N) γ.1).map (Int.castRingHom ℝ) * matrixZMod (Fin N) (idealIdentity ℝ Q) →
      T ≤ T ^ a * ℓ ^ 2 / cardEqT D u * ‖D.castGt (g * adjoinEqA D γ) u‖ ^ 2 ∧ MvPolynomialCardCondition_2 ((W * matrixZMod (Fin N) γ.1 * matrixZMod (Fin N) Q.1).map (Int.castRingHom ℝ))
        ((T ^ a * ℓ ^ 2 / cardEqT D u * ‖D.castGt (g * adjoinEqA D γ) u‖ ^ 2) ^ (e + 1)) := fun u mu F Q L ℓ γ ia hF hL analyticAtInProof eL => by
    obtain ⟨σ, p, k, R, hValueNonneg_29, residueEqZero, rk, algebraMapIdentity_6, hR, e1, e2, e3Impl⟩ := grpOverEqSpan u mu γ ia
    replace eL := (Matrix.map_mul.trans (congrArg _ (aevalIdentity_31 _ Q.1))).trans eL.symm
    have cr : ∀ A : Matrix (Fin d) (Fin N → Fin D.n) ℤ, (A.map (Int.castRingHom ℝ)).map ofRealHom = A.map (Int.castRingHom ℂ) :=
      fun A => Matrix.ext fun _ _ => ofReal_intCast _
    exact co D T x P N d _ l N2 l2Impl w1Impl d0 K w2Impl _ F p k L R ℓ σ _ _ u mu hF hL analyticAtInProof (valuePos_19 mu) hValueNonneg_29 residueEqZero rk algebraMapIdentity_6 hR (injectiveMatrixZMod (injectiveMatrixZMod submoduleInProof_20 γ) Q)
      (by rw [eL, e1, Matrix.smul_mul, Matrix.mul_assoc _ _ L])
      (by rw [← cr, eL, Matrix.map_mul, cr, e2, Matrix.smul_mul, Matrix.mul_assoc _ _ L, Matrix.mul_assoc R, ← Matrix.map_mul]) e3Impl
  have mulIdentity_28 : ∀ γ γ' Q : memPts D.n, W * matrixZMod (Fin N) γ.1 * matrixZMod (Fin N) Q.1 = W * matrixZMod (Fin N) γ'.1 * matrixZMod (Fin N) Q.1 →
      D.castGt (g * adjoinEqA D γ) = D.castGt (g * adjoinEqA D γ') := fun γ γ' Q e => funext fun u => (j1Impl _ _ 1 (by
    have := congrArg (·.map (Int.castRingHom ℂ) * matrixZMod (Fin N) (Q⁻¹.1.map (Int.castRingHom ℂ))) e
    simp only [Matrix.map_mul, aevalIdentity_31, Matrix.mul_assoc, matrixZModEqOne, mul_one] at this
    exact this.trans (one_smul _ _).symm) u).trans (one_mul _)
  have genIdentity := fun u (mu : u ∈ D.X) γ ia => (mulEqDiagonal_3 (T := 0) (matrixPosDef (yMemPts mu)) (by simp)).elim fun F q => q.elim fun F' q =>
    q.elim fun _ q => pt u mu F 1 _ _ γ ia (singleEqOne q.1 q.2.1) (matrixZMod_21 (constantCoeffEqAdd u mu).1.2.1 N2 (existsFrameMulMembership (constantCoeffEqAdd u mu).1 q.2.1)) (by positivity)
      (by rw [← matrixZModIdentity_3, ← mul_assoc, q.1, one_mul])
  have T1 : (1 : ℝ) ≤ T := by linarith
  obtain ⟨ι, γ, i₁, gcdInProof_2, gcdInProof_3, hzInProof_3, hImpIdentity⟩ := powerSeriesEqTeichmuller distBound_5 smImpl M (k := 2 * m) (logLeFinrank _ expLeNorm (fun _ _ => mulIdentity_28 _ _ 1) (r := 2 * (1 * n * 2 + c₀))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := a) T1) (one_le_pow₀ (n := 1 * n * 2 + c₀) C1)) fun u mu => ⟨_, by
      have mvPolynomialInProof := (nu D l u mu _ mvPolynomialEqSum).2.2.1
      rw [InvariantKernel.matrixZMod, A.castGtEqOne_2 distBound_5 mu, oneIdentity_110 distBound_5, norm_one, one_pow, div_one, mul_one] at mvPolynomialInProof
      refine (div_le_iff₀ (valuePos_19 mu)).2 ((le_mul_of_one_le_right (by positivity) (mvPolynomialInProof.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg zero_le_one ((matrixIdentity_37 _ _).ge.trans' ((addBound_2 mvPolynomialEqSum).valueNonneg_12 _))) (constantCoeffEqAdd u mu).2 _) (valuePos_19 mu).le))).trans_eq ?_)
      generalize 1 + ‖u‖ = s
      ring, fun γ ia => (genIdentity u mu γ ia).imp_left T1.trans⟩) (by omega)
  have singleMembership : ∀ Q : memPts D.n, Function.Injective fun i (p : Fin d × (Fin N → Fin D.n)) =>
      (W * matrixZMod (Fin N) (γ i).1 * matrixZMod (Fin N) Q.1) p.1 p.2 := fun Q i j q => gcdInProof_3 i j (mulIdentity_28 _ _ Q (Matrix.ext fun a b => congrFun q (a, b)))
  refine ⟨_, hzInProof_3, ?_, fun u mu => ?_⟩
  swap
  · have q := fun i => genIdentity u mu _ (canonicalHeightsMulNonneg (gcdInProof_2 i))
    have o := fun i => one_le_pow₀ (n := e + 1) (T1.trans (q i).1)
    exact logDetEqMax _ _ _ _ _ _ _ expLeNorm (singleMembership 1) (pow_nonneg (div_nonneg (mul_nonneg (pow_nonneg T.cast_nonneg _) (sq_nonneg _)) (valuePos_19 mu).le) _)
      fun i => ⟨o i, fun p => (q i).2 p.1 p.2,
      (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (o i)) _)) (o i)).trans (algebraicIndependentEqZero t (q i).1 prodEqMul)⟩
  clear genIdentity constantCoeffEqAdd nu co equivPerm algebraMapInProof_10 grpOverEqSpan w2Impl submoduleExpSym submoduleInProof_20 hValuationEqMax hzInProof_3
  have eyImpl := S.pt.2.2.2
  rw [← eyImpl] at t1
  have hy := t1.1
  have gy := valuePos_19 hy
  obtain ⟨χ, hχ⟩ := submoduleMatrixIdentity (p := Fin d) (κ := Fin N) p1
  have re : StarCastGtCondition D (exp (ad D.L ℝ h)) := expMembership_2 D h
  have k1Impl : ‖D.castGt g y‖ ^ 2 = Real.exp χ ^ 2 * cardEqT D y := by
    have k1Impl := congrArg norm (j1Impl ((exp (ad D.L ℝ h)).map ofRealHom) 1 (Real.exp χ) (by
      rw [← aevalIdentity_31, matrixZModEqOne_2, Matrix.mul_one, show W.map (Int.castRingHom ℂ) = (W.map (Int.castRingHom ℝ)).map ofRealHom from
        Matrix.ext fun _ _ => (ofReal_intCast _).symm, ← Matrix.map_mul, show _ * matrixZMod _ _ = Real.exp χ • W.map (Int.castRingHom ℝ) from
        funext fun k => matrixZModEqExp (congrFun (hχ _ wK) k)]
      exact Matrix.ext fun _ _ => ofReal_mul _ _) x)
    have k2Impl := A.mvPolynomialIdentity_37 re hx
    rw [show D.castGt (g * Matrix.map _ ofRealHom) x = _ from A.castGtIdentity_4 re hx g, ← eyImpl, norm_mul, norm_mul, mul_one, norm_real,
      Real.norm_of_nonneg (Real.exp_pos χ).le] at k1Impl
    rw [← eyImpl] at k2Impl
    refine mul_right_cancel₀ (valuePos_19 hx).ne' ?_
    generalize ‖mvPolynomialInProof_22 D _ x‖ = J, ‖D.castGt g y‖ = j, ‖D.castGt g x‖ = i at k1Impl k2Impl g2
    linear_combination (cardEqT D y * (j * J + Real.exp χ * i)) * k1Impl - j ^ 2 * k2Impl + Real.exp χ ^ 2 * cardEqT D y * g2
  obtain ⟨F, F', δ, f1, f2, f3Impl⟩ := mulEqDiagonal_3 (matrixPosDef (yMemPts hx)) (matrixIdentity_240 (yMemPts hx) ((iffMulVecLinApplyMulVecNeg (yMemPts hx)).1 S.pt.2.2.1))
  have sp := fun i => pt y hy (exp (ad D.L ℝ h) * F) P (diagonal (fun I => if ∑ j, δ (I j) < χ then 0 else Real.exp (-∑ j, δ (I j))) *
    matrixZMod (Fin N) (F' * idealIdentity ℝ P)) (Real.exp (-χ) * T ^ (1 * n)) _ (canonicalHeightsMulNonneg (gcdInProof_2 i)) (fun j => by
      rw [← mulVec_mulVec, eyImpl, idealIdentityMulVecMulVecEq re.1, singleEqOne f1 f2]) (fun I J => by
      rw [diagonal_mul, abs_mul]
      refine mul_le_mul ?_ (matrixZMod_21 t N2 (existsFrameMulMembership K f2) I J) (abs_nonneg _) (Real.exp_pos _).le
      split_ifs with q
      exacts [abs_zero.trans_le (Real.exp_pos _).le, (Real.abs_exp _).trans_le (Real.exp_le_exp.2 (neg_le_neg (not_lt.1 q)))])
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg T.cast_nonneg _)) (by
      rw [show matrixZMod (Fin N) (idealIdentity ℝ P) = matrixZMod (Fin N) F * matrixZMod (Fin N) (F' * idealIdentity ℝ P) by rw [← matrixZModIdentity_3, ← mul_assoc, f1, one_mul],
        show exp (ad D.L ℝ h) * F = F * diagonal fun i => Real.exp (δ i) by
          rw [f3Impl, ← inv_eq_right_inv f1, Matrix.exp_conj _ _ (.of_mul_eq_one _ f1), Matrix.exp_diagonal, inv_eq_right_inv f1, mul_assoc,
            mul_eq_one_comm.1 f1, mul_one, Pi.exp_def, Real.exp_eq_exp_ℝ],
        matrixZModIdentity_3 F, show matrixZMod (Fin N) (diagonal _) = _ from diagonalIdentity_6 _, Matrix.map_mul, aevalIdentity_31]
      simp only [← Matrix.mul_assoc]
      refine congrArg (· * _) (Matrix.ext fun a I => ?_)
      rw [mul_diagonal, mul_diagonal, ← Real.exp_sum]
      split_ifs with q
      · exact (mul_zero _).trans (low f1 f3Impl hχ (fun w m μ l z a => matrixMemSubmoduleMatrix_3 (p2 μ l z a) m) wK (castRingHomMemSubgroup withLpEqStar sp M3Impl (gcdInProof_2 i)) a I q).symm
      · rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
  have k2Impl : T ^ a * (Real.exp (-χ) * T ^ (1 * n)) ^ 2 / cardEqT D y * ‖D.castGt (g * adjoinEqA D (γ i₁)) y‖ ^ 2 = T ^ (a + 1 * n * 2) := by
    rw [(hImpIdentity y hy).1, k1Impl, Real.exp_neg, pow_add, pow_mul _ _ 2]
    clear * - gy
    field_simp
  have cg : ∀ i, (W * matrixZMod (Fin N) (γ i).1 * matrixZMod (Fin N) P.1).map (Int.castRingHom (ZMod M)) =
      (W * matrixZMod (Fin N) P.1).map (Int.castRingHom (ZMod M)) := fun i => by
    rw [Matrix.map_mul, Matrix.map_mul, aevalIdentity_31, show (γ i).1.map (Int.castRingHom (ZMod M)) = Matrix.map 1 (Int.castRingHom (ZMod M)) from
      Matrix.ext fun a b => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((((canonicalHeights D M).1 _).1 (gcdInProof_2 i)).2 a b)).symm, ← aevalIdentity_31,
      matrixZModEqOne_2, ← Matrix.map_mul, Matrix.mul_one, ← Matrix.map_mul]
  have frameInProof_6 := mvPolynomialEqAdjoin (logDetEqMax _ _ _ _ · · · expLeNorm (singleMembership P)) t (hImpIdentity y hy).2.of_norm (fun i => ⟨(sp i).1, fun p => ⟨(sp i).2 p.1 p.2,
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun ((cg i₁).trans (cg i).symm) p.1) p.2)⟩⟩) (singleMembership P) k2Impl prodEqMul
      (by exact_mod_cast IsLeastCondition)
  have tendstoGtAtTop : 0 ≤ InvariantKernel.matrixZMod D y x := div_nonneg (mul_pos gy (valuePos_19 hx)).le (sq_nonneg _)
  have frameInProof_21 : 0 < ‖D.castGt g y‖ ^ 2 := k1Impl ▸ mul_pos (pow_pos (Real.exp_pos χ) 2) gy
  rw [idealEqLog, mul_comm 2 m, pow_mul (cardEqT D y), pow_mul (InvariantKernel.matrixZMod D y x), Real.sqrt_sq (pow_nonneg gy.le _), Real.sqrt_sq (pow_nonneg tendstoGtAtTop _), mul_assoc,
    ← mul_pow, ← mul_assoc, mul_comm m 2]
  refine le_trans ?_ (mul_le_mul frameInProof_6 (pow_le_pow_left₀ frameInProof_21.le (mvPolynomialEqLam b1Impl mvPolynomialInProof_12 t1 t2 g1 g2) m)
    (pow_nonneg frameInProof_21.le _) ((norm_nonneg _).trans frameInProof_6))
  rw [(hImpIdentity y hy).1, norm_div, norm_one, norm_pow, pow_mul, one_div_mul_cancel (pow_pos frameInProof_21 m).ne']
end PureShimura.AutomorphicForms.G.I
