import P.InvariantKernelsAndNorms.WeightFiltrations.PowerSeriesEqTeichmuller
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.InstHAddHAdd
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.WeightFiltrations.CastRingHomIdentity
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
local instance (priority := 500) PureShimuraBounds.SizeBounds.localPriority_16 {Sₜ localPriority} {carrierInProof_24 : Type} {realInProof_111 : carrierInProof_24 → ℝ} {n : carrierInProof_24 → ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => delta% PureShimura.InvariantKernel.U.eeImpl (n deltaInProof_3)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => PureShimura.InvariantKernel.U.eeImpl (n deltaInProof_3)) localPriority := hEqInProof_47
local instance PureShimuraBounds.SizeBounds.instSubring_7 {Sₜ localPriority} {n : ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (delta% PureShimura.InvariantKernel.U.eeImpl n)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (PureShimura.InvariantKernel.U.eeImpl n)) localPriority := hEqInProof_47
set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.G.I
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.U Filter Topology
open W (subgroupInProof_4 idealEqLog IsStarProjectionCondition)
open NormedSpace (exp)
open N.endInProof (mvPolynomialIff matrixGtEval inlInProof)
open scoped N.endInProof
open Complex hiding exp
open P (mvPolynomialEqSum mulEqArithmeticAction)
open B (NormedAddCommGroupNormedSpace_2 toLexInProof castMatrix_2 maxNonnegative_2)
variable {D : Dt} {T : ℝ} {x : MatrixMvPolynomialCondition D.n ℝ} {P : memPts D.n} {F F' : FlipCondition D.n ℝ}
theorem castRingHomBound_3 (z : MatrixSubringCondition) (n ν j : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 ν).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 j))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 10) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (D : Dt) (T N m : ℕ) x P (u : Fin m → MatrixMvPolynomialCondition D.n ℤ), D.n ≤ n → N ≤ n →
    Fintype.card (Fin N → Fin D.n) ≤ ν → MatrixEncardCondition D x P T → (∀ i, instValuationSubringMax D x (cardIdentity_2 (u i)) ≤ T ^ j) →
    ∃ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ), d ≤ ν ∧ MvPolynomialCardCondition_2 (W.map (Int.castRingHom ℝ) * matrixZMod (Fin N) (idealIdentity ℝ P)) (T ^ c) ∧
      (∀ e : Fin m × MatrixMvPolynomialCondition D.n ℤ, W * polynomialMvPolynomial_6 D.L (Fin N) ℤ (u e.1) e.2 = 0) ∧ Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧
      ∀ w, (∀ e : Fin m × MatrixMvPolynomialCondition D.n ℤ, w ᵥ* (polynomialMvPolynomial_6 D.L (Fin N) ℤ (u e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  obtain ⟨c, z⟩ := castRingHomIdentity_11 z ν
  refine ⟨(n + (j + 1 + 1 + eeImpl n) + 1 + 1 + 1) * c, fun D T N m x P u l l' l'' s q => ?_⟩
  have t := s.2.1
  have C := addBound_2 s.1
  obtain ⟨d, W, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, hValuationEqMax⟩ := z _ _ (fun e : Fin m × Fin D.n => matrixZMod (Fin N) P⁻¹.1 *
      (polynomialMvPolynomial_6 D.L (Fin N) ℤ (u e.1) (P.1ᵀ e.2) * matrixZMod (Fin N) P.1)) (T ^ (n + (j + 1 + 1 + eeImpl n) + 1 + 1)) l'' fun e I J => by
    have k := forallFinTwoSignIdentityMap t (matrixIdentity_37 x _ ▸ q e.1) (s.ackMembership e.2) (C.valueNonneg_12 _)
    have k1Impl := matrixCard_4 (κ := Fin N) (X := idealIdentity ℝ P⁻¹ * (ad D.L ℝ ⁅cardIdentity_2 (u e.1), elimInProof_5 P e.2⁆ * idealIdentity ℝ P)) (fun a b => differentiableOnIdentity t (by
      rw [existsNeZeroInjective, ← mulVec_mulVec, ← mvPolynomialInProof_199]
      exact s.isTranscendenceBasisEqTrdeg l ((C.mvPowerSeriesDvdDiagonal _ _).trans (forallFinTwoSignIdentityMap t ((C.mvPowerSeriesDvdDiagonal _ _).trans k) (s.ackMembership b) (C.valueNonneg_12 _))) a) le_rfl) I J
    replace k1Impl := k1Impl.trans (forallFinTwoSignIdentityMap t (powBoundInProof_40 ((Fintype.card_fin N).trans_le l') t) le_rfl (by positivity))
    have k2Impl := (mul_le_of_le_one_right (abs_nonneg _) (matrixInProof_489 I J)).trans (differentiableOnIdentity t (j := n + (j + 1 + 1 + eeImpl n) + 1) ((C.matrixInProof_58 _ _).trans k)
      (by omega))
    have r : ∀ v : MatrixMvPolynomialCondition D.n ℤ, Int.castRingHom ℝ ∘ v = cardIdentity_2 v := fun v => funext fun i => (cardIdentityIdentity_2 v i).symm
    rw [← Int.cast_le (R := ℝ), Int.cast_abs, Int.cast_natCast, Nat.cast_pow]
    change |(Matrix.map _ (Int.castRingHom ℝ)) I J| ≤ _
    rw [Matrix.map_mul, Matrix.map_mul, aevalIdentity_31, aevalIdentity_31, ringHomMapMulVecEq_2, r, r, ← elimEqCardIdentity, polynomialMvPolynomial_6, LinearMap.mk₂_apply, add_mul, smul_mul_assoc,
      smul_mul_assoc, one_mul, ← matrixZModEqMatrix (g := P.1.map (Int.castRingHom ℝ)) (x' := ad D.L ℝ (_ *ᵥ _)) ((mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) (idealIdentityIdentity P).1).trans (one_mul _))), mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc,
      mul_eq_one_comm.1 (matrixZModEqOne ℝ N P), one_mul, two_smul]
    exact (abs_add_le _ _).trans (linearMapAddApply t ((abs_add_le _ _).trans (linearMapAddApply t k1Impl k1Impl)) ((abs_mul _ _).trans_le k2Impl))
  have i1Impl : matrixZMod (Fin N) P.1 * matrixZMod (Fin N) P⁻¹.1 = 1 := by rw [← matrixZModIdentity_3, P.mul_inv, matrixZModEqOne_2]
  refine ⟨d, W * matrixZMod (Fin N) P⁻¹.1, w1Impl, fun a b => ?_, fun e => ?_, injectiveMatrixZMod submoduleInProof_20 _, fun w k => ?_⟩
  · rw [Matrix.map_mul, aevalIdentity_31, Matrix.mul_assoc, show _ * matrixZMod (Fin N) (idealIdentity ℝ P) = 1 from matrixZModEqOne ℝ N P⁻¹, Matrix.mul_one, pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (linearMapAddApply t le_rfl (t.trans (le_self_pow₀ (by linarith) (by omega)))) c)
    rw [map_apply, eq_intCast]
    exact_mod_cast w2Impl a b
  · rw [← one_mulVec e.2, ← P.mul_inv, ← mulVec_mulVec, ← vecMul_transpose, vecMul_eq_sum, map_sum, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrArg (· * matrixZMod (Fin N) P⁻¹.1) (submoduleExpSym (e.1, i))
    simp only [Matrix.mul_assoc, i1Impl, mul_one, Matrix.zero_mul] at this
    rw [map_smul, Matrix.mul_smul, Matrix.mul_assoc, this, smul_zero]
  obtain ⟨v, hvImpl⟩ := hValuationEqMax (w ᵥ* matrixZMod (Fin N) (P.1.map (Int.castRingHom ℂ))) fun e => by
    rw [Matrix.map_mul, Matrix.map_mul, aevalIdentity_31, vecMul_vecMul, ← mul_assoc, matrixZModEqOne, one_mul, ← vecMul_vecMul, k (e.1, _), zero_vecMul]
  exact ⟨v, by rw [Matrix.map_mul, aevalIdentity_31, ← vecMul_vecMul, ← hvImpl, vecMul_vecMul, matrixZModEqOne, vecMul_one]⟩
theorem matrixSubring_17 (nu : MvPolynomialTopCondition_10) (n ν c : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 ν).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 9) PureShimuraBounds.SizeBounds.subringInProof_5 fun (a : ℕ) => PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 ν).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 9) PureShimuraBounds.SizeBounds.subringInProof_5 fun (e : ℕ) => ∀ (D : Dt) (T : ℝ) x P (N d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℝ),
    D.n ≤ n → N ≤ n → Fintype.card (Fin N → Fin D.n) ≤ ν → d ≤ ν → d ≠ 0 → MatrixEncardCondition D x P T → MvPolynomialCardCondition_2 (W * matrixZMod (Fin N) (idealIdentity ℝ P)) (T ^ c) →
    ∀ (Z : Matrix (Fin d) (Fin N → Fin D.n) ℤ) (F p k : FlipCondition D.n ℝ) (L : Matrix (Fin N → Fin D.n) (Fin N → Fin D.n) ℝ) (R : FlipCondition d ℂ) (ℓ σ j G : ℝ), ∀ y ∈ D.X,
      (∀ j, 𝐐[D, y] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1) → MvPolynomialCardCondition_2 L ℓ → 0 ≤ ℓ → 0 < G → 0 < σ → StarCastGtCondition D p → StarCastGtCondition D k → k *ᵥ y = x →
      R.det ^ 2 = 1 → Function.Injective (Z.map (Int.castRingHom ℂ)).vecMul →
      Z.map (Int.castRingHom ℝ) = σ • (W * matrixZMod (Fin N) p * matrixZMod (Fin N) F * L) →
      Z.map (Int.castRingHom ℂ) = (σ : ℂ) • (R * Matrix.map (W * matrixZMod (Fin N) k * matrixZMod (Fin N) F * L) ofRealHom) →
      j ^ 2 * InvariantKernel.matrixZMod D (p *ᵥ y) x = σ ^ 2 * G →
        T ≤ T ^ a * ℓ ^ 2 / G * j ^ 2 ∧ MvPolynomialCardCondition_2 (Z.map (Int.castRingHom ℝ)) ((T ^ a * ℓ ^ 2 / G * j ^ 2) ^ (e + 1)) := by
  obtain ⟨c₀, c0, nu⟩ := nu n
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, b = fun i => ν + (ν + c + i * n) := ⟨_, rfl⟩
  have hRelativeInequalityAtIdentity : ∀ i, PureShimuraBounds.SizeBounds.RelativeInequalityAt (PureShimuraBounds.SizeBounds.subringInProof_5 (ν + (ν + c + i * n))) (PureShimuraBounds.SizeBounds.subringInProof_5 (b i)) 0 := fun i => PureShimuraBounds.SizeBounds.RelativeInequalityAt.eq (congrFun hb i)
  refine ⟨ν + b (eeImpl n) + b (eeImpl n) + ν.factorial + 1, b ((c₀ + 1 + 1) * c₀ + eeImpl n),
    fun D T x P N d W l l1 l2Impl expLeNorm d0 s w Z F p k L R ℓ σ j G y m hF hL analyticAtInProof EvalEvalCondition hValueNonneg_29 residueEqZero rk algebraMapIdentity_6 hR existsEqNegOfNatSmul e1 e2 e3Impl => ?_⟩
  have t := s.2.1
  have logHeightBound : ∀ g (u : ℝ) i, StarCastGtCondition D g → T ≤ u → (∀ j, 𝐐[D, g *ᵥ y] (totalDegreeEqElim P j) (totalDegreeEqElim P j) ≤ u ^ i) →
      MvPolynomialCardCondition_2 (W * matrixZMod (Fin N) g * matrixZMod (Fin N) F * L) (u ^ b i * ℓ) := fun g u i r v q => by
    have primrecGtUnpair := t.trans v
    have := boundedDegree_11 primrecGtUnpair l2Impl (fun a b => (w a b).trans (pow_le_pow_left₀ (by linarith) v c)) (matrixZMod_21 primrecGtUnpair l1 (A := idealIdentity ℝ P⁻¹ * (g * F))
      fun a b => differentiableOnIdentity primrecGtUnpair (by
        rw [existsNeZeroInjective, ← mulVec_mulVec]
        exact (isTranscendenceBasisEqTrdeg (r.2 y m) _ a).trans (by rw [idealIdentityMulVecMulVecEq r.1, hF, one_mul]; exact q a)) le_rfl) (by positivity)
    rw [← pow_add, Matrix.mul_assoc, ← matrixZModIdentity_3, ← mul_assoc, (idealIdentityIdentity P).1, one_mul, matrixZModIdentity_3, ← Matrix.mul_assoc] at this
    exact hb ▸ boundedDegree_11 primrecGtUnpair l2Impl this hL analyticAtInProof
  have k1Impl := oneLeCard_2 d0 Z existsEqNegOfNatSmul hR (logHeightBound k T _ rk le_rfl (algebraMapIdentity_6 ▸ (s.evalIdentity_3 l).2)) e2
  have k2Impl := mul_le_mul_of_nonneg_left (forallFinTwoSignIdentityMap t (forallFinTwoSignIdentityMap t (forallFinTwoSignIdentityMap t (powBoundInProof_40 l2Impl t) (le_refl (T ^ b (eeImpl n))) (by positivity))
    (le_refl (T ^ b (eeImpl n))) (by positivity)) (powBoundInProof_40 (Nat.factorial_le expLeNorm) t) (by positivity)) (sq_nonneg (σ * ℓ))
  replace k2Impl := (k1Impl.trans_eq (by ring)).trans k2Impl
  obtain ⟨tendstoGtAtTop, r1, -, r2, -⟩ := nu D l _ (residueEqZero.2 y m) x s.1
  have q0 : 0 ≤ derivLogDeriv D x (p *ᵥ y) := (matrixIdentity_37 _ _).ge.trans' ((addBound_2 s.1).valueNonneg_12 _)
  have a1 : 1 ≤ T ^ (ν + b (eeImpl n) + b (eeImpl n) + ν.factorial) := one_le_pow₀ (by linarith)
  rw [pow_succ T]
  generalize T ^ (ν + b (eeImpl n) + b (eeImpl n) + ν.factorial) = A, InvariantKernel.matrixZMod D (p *ᵥ y) x = ρ, derivLogDeriv D x (p *ᵥ y) = δ at *
  obtain ⟨u, hu⟩ : ∃ u, u = A * T * ℓ ^ 2 / G * j ^ 2 := ⟨_, rfl⟩
  try have hRelativeInequalityAtIdentity := PureShimuraBounds.SizeBounds.RelativeInequalityAt.eq hu
  have k3 : u * ρ = T * ((σ * ℓ) ^ 2 * A) := by rw [hu, mul_assoc, e3Impl]; field_simp
  have k4 : u * ρ ≤ u := mul_le_of_le_one_right (by rw [hu]; positivity) ((le_mul_of_one_le_right tendstoGtAtTop.le
    (le_add_of_nonneg_right (by positivity))).trans r1)
  have k5 : T ≤ u * ρ := k3 ▸ le_mul_of_one_le_right (by linarith) k2Impl
  have v := k5.trans k4
  have primrecGtUnpair := t.trans v
  have k6 : (σ * ℓ) ^ 2 ≤ u ^ 1 := by nlinarith [le_mul_of_one_le_right (sq_nonneg (σ * ℓ)) a1]
  have frameInProof_6 : δ / c₀ ≤ u ^ 1 := le_of_mul_le_mul_left (by linarith) tendstoGtAtTop
  rw [div_le_iff₀' (Nat.cast_pos.2 c0)] at frameInProof_6
  have frameInProof_7 := linearMapAddApply primrecGtUnpair (one_le_pow₀ (by linarith)) ((le_abs_self _).trans (differentiableOnIdentity primrecGtUnpair ((Real.sq_sqrt q0).trans_le (frameInProof_6.trans
    (forallFinTwoSignIdentityMap primrecGtUnpair (powBoundInProof_40 le_rfl primrecGtUnpair) le_rfl (by positivity)))) le_rfl))
  rw [← hu, e1]
  refine ⟨v, fun a i => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hValueNonneg_29]
  refine (mul_le_mul_of_nonneg_left (logHeightBound p u _ residueEqZero v (fun j => (matrixIdentity_37 _ _).ge.trans ((r2 _).trans (forallFinTwoSignIdentityMap primrecGtUnpair ((pow_le_pow_left₀
    (by positivity) frameInProof_7 _).trans_eq (pow_mul _ _ _).symm) ((matrixIdentity_37 _ _).trans_le (((s.evalIdentity_3 l).2 j).trans (pow_le_pow_left₀ (by linarith) v _)))
      ((matrixIdentity_37 _ _).ge.trans' ((addBound_2 s.1).valueNonneg_12 _))))) a i) hValueNonneg_29.le).trans ((mul_left_comm _ _ _).trans_le ?_)
  exact forallFinTwoSignIdentityMap primrecGtUnpair le_rfl ((le_abs_self _).trans (differentiableOnIdentity primrecGtUnpair k6 le_rfl)) (by positivity)
end PureShimura.AutomorphicForms.G.I
