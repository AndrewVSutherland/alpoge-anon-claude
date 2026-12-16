import P.InvariantKernelsAndNorms.WeightFiltrations.DiagonalLieSkew
import P.SiegelModularVarieties.PureShimuraAssembly.Shift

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
theorem boundedDegree_11 (t : 2 ≤ T) {p q r : Type} [Fintype q] {A : Matrix p q ℝ} {B : Matrix q r ℝ} {ν i : ℕ} {β : ℝ} (l : Fintype.card q ≤ ν)
    (a : MvPolynomialCardCondition_2 A (T ^ i)) (b : MvPolynomialCardCondition_2 B β) (z : 0 ≤ β) : MvPolynomialCardCondition_2 (A * B) (T ^ (ν + i) * β) := fun j k =>
  (a.mul b j k).trans (mul_le_mul_of_nonneg_right (forallFinTwoSignIdentityMap t (powBoundInProof_40 l t) le_rfl (by positivity)) z)
theorem matrixZMod_21 (t : 2 ≤ T) {p q : Type} {A : Matrix p q ℝ} {N n i : ℕ} (l : N ≤ n) (a : MvPolynomialCardCondition_2 A (T ^ i)) :
    MvPolynomialCardCondition_2 (matrixZMod (Fin N) A) (T ^ (i * n)) := fun j k => (a.matrixZMod j k).trans (by
  rw [← pow_mul, Fintype.card_fin]
  exact idealBound t (Nat.mul_le_mul_left _ l))
theorem existsNeZeroInjective (A : FlipCondition D.n ℝ) (i j : Fin D.n) : (idealIdentity ℝ P⁻¹ * A) i j = (elimInProof_5 P).repr (A *ᵥ Pi.single j 1) i := by
  rw [elimEqIdealIdentity, mulVec_mulVec, mulVec_single_one]
  rfl
theorem matrixInProof_17 (e : D.summableGtExp x = F'ᵀ * F') (v : MatrixMvPolynomialCondition D.n ℝ) : 𝐐[D, x] v v = (F' *ᵥ v) ⬝ᵥ F' *ᵥ v := by
  rw [N.endInProof.idealIdentity_4, e, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem singleEqOne (u : F * F' = 1) (e : D.summableGtExp x = F'ᵀ * F') (j : Fin D.n) : 𝐐[D, x] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1 := by
  rw [matrixInProof_17 e, mulVec_mulVec, mul_eq_one_comm.1 u, one_mulVec, single_dotProduct, one_mul, Pi.single_eq_same]
theorem existsFrameMulMembership (s : MatrixEncardCondition D x P T) (e : D.summableGtExp x = F'ᵀ * F') : MvPolynomialCardCondition_2 (F' * idealIdentity ℝ P) (T ^ 1) := fun i j => differentiableOnIdentity s.2.1 (le_trans (by
  rw [matrixInProof_17 e, mvPolynomialInProof_199, mulVec_mulVec, mulVec_single_one, sq]
  exact Finset.single_le_sum (f := fun i => (F' * idealIdentity ℝ P) i j * (F' * idealIdentity ℝ P) i j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
    (s.ackMembership j)) le_rfl
theorem matrixZModEqOne (R : Type) [CommRing R] (N : ℕ) (γ : memPts D.n) : matrixZMod (Fin N) (γ.1.map (Int.castRingHom R)) *
    matrixZMod (Fin N) (γ⁻¹.1.map (Int.castRingHom R)) = 1 := (matrixZModIdentity_3 _ _).symm.trans ((congrArg _ (idealIdentityIdentity γ).1).trans matrixZModEqOne_2)
theorem injectiveMatrixZMod {d N : ℕ} {W : Matrix (Fin d) (Fin N → Fin D.n) ℤ} (h : Function.Injective (W.map (Int.castRingHom ℂ)).vecMul)
    (γ : memPts D.n) : Function.Injective ((W * matrixZMod (Fin N) γ.1).map (Int.castRingHom ℂ)).vecMul := fun u v e => h (by
  simpa only [Matrix.map_mul, aevalIdentity_31, vecMul_vecMul, Matrix.mul_assoc, matrixZModEqOne, Matrix.mul_one] using
    congrArg (· ᵥ* matrixZMod (Fin N) (γ⁻¹.1.map (Int.castRingHom ℂ))) e)
theorem oneLeNorm (D : Dt) : ∃ C : ℝ, 1 ≤ C ∧ ∀ u ∈ D.X, MatrixEncardCondition D u 1 (C * (1 + ‖u‖) ^ 2) ∧ 1 + derivLogDeriv D D.y₀ u ≤ C * (1 + ‖u‖) ^ 2 := by
  have C := addBound_2 (mvPolynomialEqSum (D := D))
  obtain ⟨A, A0Impl, hA⟩ : ∃ A, 0 ≤ A ∧ ∀ i, 𝐐[D, D.y₀] (elimInProof_5 1 i) (elimInProof_5 1 i) ≤ A := ⟨_, Finset.sum_nonneg fun _ _ => C.valueNonneg_12 _, fun i =>
    Finset.single_le_sum (f := fun i => 𝐐[D, D.y₀] (elimInProof_5 1 i) (elimInProof_5 1 i)) (fun _ _ => C.valueNonneg_12 _) (Finset.mem_univ i)⟩
  obtain ⟨α, a1, a2, a3, a4Impl⟩ : ∃ α : ℝ, 1 ≤ α ∧ A ≤ α ∧ D.n ≤ α ∧ D.n ^ 2 * A ≤ α :=
    ⟨max (max 1 A) (max D.n (D.n ^ 2 * A)), by simp, by simp, by simp, by simp⟩
  refine ⟨5 * α ^ 2, by nlinarith, fun u m => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (1 + ‖u‖) ^ 2 := ⟨_, rfl⟩
  have s1 : 1 ≤ s := hs ▸ one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have k := diagonalLePow (P := 1) (v := u) (A := s * A) mvPolynomialEqSum fun i => mul_le_mul (by
    rw [elimEqIdealIdentity, inv_one, show idealIdentity ℝ (1 : memPts D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec, hs, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm u i).trans (le_add_of_nonneg_left zero_le_one)) 2) (hA i) (C.valueNonneg_12 _)
      (by linarith)
  replace k := k.trans ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left a4Impl (by linarith)))
  have k1Impl : α ≤ s * α := le_mul_of_one_le_left (by linarith) s1
  have k2Impl : s * α ≤ s * α * α := le_mul_of_one_le_right (by linarith) a1
  rw [← hs, derivLogDeriv, matrixIdentity_37]
  exact ⟨⟨m, by linarith, fun i => (aevalIdentity_5 C u _).trans ((mul_le_mul (show _ ≤ 1 + 2 * (s * α) by linarith) ((hA i).trans a2)
    (C.valueNonneg_12 _) (by linarith)).trans (by linarith))⟩, by linarith [C.matrixGt_4 u D.y₀, negMulNegMulAssocLe D.mem]⟩

theorem castRingHomIdentity_13 (z : ContainsSpecialLinearCardCondition_4) (n ν j : ℕ) : ∃ c : ℕ, ∀ (D : Dt) (T N m : ℕ) x P (u : Fin m → MatrixMvPolynomialCondition D.n ℤ), D.n ≤ n → N ≤ n →
    Fintype.card (Fin N → Fin D.n) ≤ ν → MatrixEncardCondition D x P T → (∀ i, instValuationSubringMax D x (cardIdentity_2 (u i)) ≤ T ^ j) →
    ∃ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ), d ≤ ν ∧ MvPolynomialCardCondition_2 (W.map (Int.castRingHom ℝ) * matrixZMod (Fin N) (idealIdentity ℝ P)) (T ^ c) ∧
      (∀ e : Fin m × MatrixMvPolynomialCondition D.n ℤ, W * polynomialMvPolynomial_6 D.L (Fin N) ℤ (u e.1) e.2 = 0) ∧ Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧
      ∀ w, (∀ e : Fin m × MatrixMvPolynomialCondition D.n ℤ, w ᵥ* (polynomialMvPolynomial_6 D.L (Fin N) ℤ (u e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  obtain ⟨c, z⟩ := castRingHomIdentity_5 z ν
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

theorem sMemEval (nu : PrimrecPrimrecRelCondition_2) (n ν c : ℕ) : ∃ a e : ℕ, ∀ (D : Dt) (T : ℝ) x P (N d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℝ),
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

theorem powerSeriesEqTeichmuller (cn : BasisAevalIdentityCondition) (smImpl : CastGtCardCondition) (M : ℕ) {g : FlipCondition D.n ℂ} {C : ℝ} {c k : ℕ} (h : NormedAddCommGroupNormedSpace_2 g C c) (hk : 2 * c + 2 ≤ k) :
    ∃ (ι : Type) (γ : ι → memPts D.n) (i₁ : ι), (∀ i, γ i ∈ D.subMembership M) ∧ (∀ i j, D.castGt (g * adjoinEqA D (γ i)) = D.castGt (g * adjoinEqA D (γ j)) → i = j) ∧
      D.subringInProof_4 M k (fun y => ∑' i, 1 / D.castGt (g * adjoinEqA D (γ i)) y ^ k) ∧ ∀ y ∈ D.X, D.castGt (g * adjoinEqA D (γ i₁)) y = D.castGt g y ∧
        Summable fun i => ‖1 / D.castGt (g * adjoinEqA D (γ i)) y ^ k‖ := by
  choose γ hγ eγ using fun φ : toLexInProof M g => φ.2
  have ia := fun δ (h : δ ∈ D.subMembership M) => (((canonicalHeights D M).1 δ).1 h).1
  have ev : ∀ i y (hy : y ∈ D.X), D.castGt (g * adjoinEqA D (γ i)) y = i.1 ⟨y, hy⟩ := fun i y hy => (congrFun (eγ i) ⟨y, hy⟩).symm
  have co := fun δ h y hy => (cn D).1 _ (mulEqArithmeticAction (ia δ h)).1 y hy _ ((mulEqArithmeticAction (ia δ h)).2.2 y hy)
  have am := fun δ h y hy => ((mulEqArithmeticAction (ia δ h)).2.2 y hy).1
  obtain ⟨s1, s2⟩ := smImpl D _ (fun i => g * adjoinEqA D (γ i)) (fun _ _ => 1) (max C 1) c
    (fun _ => ⟨fun _ => 1, differentiableOn_const _, fun _ _ => rfl⟩) (fun y hy => ⟨fun i =>
      ⟨((h y hy).1 _ (ia _ (hγ i))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (norm_nonneg _)), norm_one.le.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_right (norm_nonneg _)))))⟩, fun T hT s hs => by
      have := (h y hy).2 T hT (s.map (Function.Embedding.subtype _)) fun φ hφ => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hφ
        exact ⟨_, ia _ (hγ i), eγ i, hs i hi⟩
      rw [Finset.card_map] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) k hk
  refine ⟨_, γ, ⟨_, 1, one_mem _, rfl⟩, hγ, fun i j e => Subtype.ext (funext fun x => by rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, e]),
    ⟨s1, fun δ hδ y hy => ?_⟩, fun y hy => ⟨(ev _ y hy).trans (congrArg (D.castGt · y) (by rw [maxNonnegative_2, mul_one])),
      (s2 {y} (Set.singleton_subset_iff.2 hy) isCompact_singleton 1 one_pos).elim fun _ h => (h y rfl).1⟩⟩
  obtain ⟨r, zMod_7⟩ : ∃ r : ∀ δ ∈ D.subMembership M, toLexInProof M g → toLexInProof M g, ∀ δ h i, ∀ x ∈ D.X,
      D.castGt (g * adjoinEqA D (γ (r δ h i))) x = D.castGt (g * adjoinEqA D (γ i * δ)) x :=
    ⟨fun δ h i => ⟨_, γ i * δ, mul_mem (hγ i) h, rfl⟩, fun δ h i x hx => ev _ x hx⟩
  have rr : ∀ δ δ' h h', δ * δ' = 1 → ∀ i, r δ' h' (r δ h i) = i := fun δ δ' h h' e i => Subtype.ext (funext fun x => by
    rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, zMod_7 _ _ _ _ x.2, castMatrix_2, ← mul_assoc, (co δ' h' _ x.2).2.1, zMod_7 _ _ _ _ (am δ' h' _ x.2),
      ← (co δ' h' _ x.2).2.1, mul_assoc, ← castMatrix_2, mul_assoc, e, mul_one])
  show ∑' i, 1 / D.castGt (g * adjoinEqA D (γ i)) (arithmeticAction δ y) ^ k = D.castGt (adjoinEqA D δ) y ^ k * ∑' i, 1 / D.castGt (g * adjoinEqA D (γ i)) y ^ k
  rw [← (Equiv.mk (r δ hδ) (r δ⁻¹ (inv_mem hδ)) (rr _ _ _ _ (mul_inv_cancel _)) (rr _ _ _ _ (inv_mul_cancel _))).tsum_eq
    fun i => 1 / D.castGt (g * adjoinEqA D (γ i)) y ^ k, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [Equiv.coe_fn_mk, zMod_7 _ _ _ _ hy, castMatrix_2, ← mul_assoc, (co δ hδ y hy).2.1, mul_pow, one_div, one_div, mul_inv,
    mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (co δ hδ y hy).1), mul_one]

end PureShimura.AutomorphicForms.G.I
