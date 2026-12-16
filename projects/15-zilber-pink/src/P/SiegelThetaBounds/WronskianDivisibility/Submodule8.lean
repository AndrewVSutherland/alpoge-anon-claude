import P.SiegelModularVarieties.PureShimuraAssembly.ComapIdentityIsGaloisCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeWronskians.PairwiseOfForallProdEqTheory
open Matrix Complex Polynomial PureShimura.L PureShimura.H PureShimura.H.MaxStepsIsLeTheory
open PureShimura.N.LeOrderSmulMonomialOneEqTheory (mvPowerSeries_3 isIntegralInProof_16)
open PureShimuraBounds (A ContainsSpecialLinearImpl)
open PureShimuraBounds.ValInvImpTheory (up factorialBound coeffEqSupport monotoneIterateOfIdLeLtAckRightLe)
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ}

set_option maxHeartbeats 800000 in
theorem commuteIdentity_4 (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) (kf : PureShimuraBounds.submoduleInProof_11.ContainsSpecialLinearIsGalois) (adjoinMembership_2 : PureShimuraBounds.submoduleInProof_11.MvPolynomialCardCondition_6) {R N₀ : ℕ} (sd : PureShimuraBounds.mvPowerSeries_3 D R) (subIffAsIdeal : PureShimuraBounds.CanonicalModels.subgroupEquiv_3 D R y) (inlInr_2 : 0 < N₀)
    (hRBound_3 : N₀ ≤ R) {K : snocLast} [FiniteDimensional ℚ K] [IsGalois ℚ K] (rk : Module.finrank ℚ K ≤ A 9 R) (matrixInProof_172 : I ∈ K)
    (toSubringInProof : ∀ i, comapIdentity y i ∈ K) (θ : K) (t0 : PureShimuraBounds.IsAlgebraicSubringCondition (A 1 R) θ) (t1 : IsIntegral ℤ θ)
    (t2 : Function.Injective fun τ : K ≃ₐ[ℚ] K => (τ θ : ℂ)) : ∃ c ≤ A 60 R, ∀ Z N : ℕ, 2 ≤ Z →
    0 < N → N ≤ 2 ^ Z → ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧
      O.valuation (l : ℂ) < 1 ∧ O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, Dd D q g ∧ valuationStrictBound D g y = y ∧
        (∀ i j, mvPowerSeries_3 K q (idealEqFinrank g i j)) ∧ (∀ v, (∀ σ : ℂ ≃+* ℂ, ComapIdentityIsGaloisCondition D y (σ ∘ v)) → ∃ l, mvPowerSeries_3 K q l ∧ idealEqFinrank g *ᵥ v = l • v) ∧
        Commute (idealEqFinrank g) (D.ofRealIdentity_2 y) ∧
        Module.End.IsSemisimple (toLinAlgEquiv' (idealEqFinrank g)) ∧ ∃ π, ∃ H ∈ algebraMapLeMul _ O.toSubring, ∃ H' ∈ algebraMapLeMul _ O.toSubring, π ≠ 0 ∧
          O.valuation (σ π) < 1 ∧ H * H' = 1 ∧ idealEqFinrank g = H * (evalGtIdentity D y π).map σ ∧ idealEqFinrank g⁻¹ = (evalGtIdentity D y π⁻¹).map σ * H' ∧
          (D.natDegreeNeEval_2 y).map σ ∈ algebraMapLeMul _ O.toSubring ∧ (D.pm y).map σ ∈ algebraMapLeMul _ O.toSubring := by
  have c := subIffAsIdeal.1
  have factorialBoundIdentity := sd.1
  have nR : D.n ≤ R := sd.2.1.1
  obtain ⟨s, sl, k1Impl, k2Impl, k3⟩ := subsemiringDepEqCast auImpl c K matrixInProof_172 toSubringInProof
  replace sl := sl.trans rk
  have submoduleInProof_2 := existsToRingHomToRatAlgHom K
  have mvPolynomialInProof_5 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ t1
  have tendstoGtAtTop : ∀ τ : K ≃ₐ[ℚ] K, IsIntegral ℤ (τ θ : ℂ) ∧ aeval (τ θ : ℂ) (minpoly ℤ θ) = 0 := fun τ =>
    ⟨t1.map ((K.val.comp (τ : K →ₐ[ℚ] K)).restrictScalars ℤ), (aeval_algHom_apply
      ((K.val.comp (τ : K →ₐ[ℚ] K)).restrictScalars ℤ) θ _).trans (by rw [minpoly.aeval, map_zero])⟩
  have r1 : ∀ (O : ValuationSubring ℂ) (a : ℤ), O.valuation ((minpoly ℤ θ).eval a : ℤ) < 1 →
      ∃ τ : K ≃ₐ[ℚ] K, O.valuation (a - τ θ) < 1 := fun O a h => by
    by_contra! k
    have e := congrArg (fun z : K => O.valuation z) ((Normal.splits inferInstance θ).eval_eq_prod_roots_of_monic
      ((minpoly.monic (t1.tower_top (A := ℚ))).map (algebraMap ℚ K)) a)
    refine h.not_ge (le_of_le_of_eq ?_ (e.symm.trans (congrArg O.valuation ?_)))
    · refine Multiset.prod_induction (fun z : K => 1 ≤ O.valuation z) _ (fun a b p q => (one_le_mul p q).trans_eq
        (map_mul _ _ _).symm) (map_one _).ge (Multiset.forall_mem_map_iff.2 fun r m => ?_)
      obtain ⟨τ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic θ)
        ((eval_map_algebraMap _ r).symm.trans (isRoot_of_mem_roots m))
      exact k τ
    · rw [mvPolynomialInProof_5, Polynomial.map_map, eval_intCast_map, eq_intCast]
      rfl
  obtain ⟨fd, aevalMemSubmodule⟩ : (minpoly ℤ θ).natDegree ≤ A 1 R ∧ ∀ z : ℂ, aeval z (minpoly ℤ θ) = 0 → PureShimuraBounds.IsAlgebraicSubringCondition (A 1 R) z := by
    obtain ⟨P, P0, colIdentityMemValuationSubring, BinaryPolynomialImpl, subIff⟩ := t0
    have natDegreeBound := minpoly.isIntegrallyClosed_dvd t1 subIff
    exact ⟨(natDegree_le_of_dvd natDegreeBound P0).trans colIdentityMemValuationSubring, fun z e => ⟨P, P0, colIdentityMemValuationSubring, BinaryPolynomialImpl, aeval_eq_zero_of_dvd_aeval_eq_zero natDegreeBound e⟩⟩
  have finsuppAntidiagIffDegree := minpoly.monic t1
  have evalIdentity_4 := minpoly.natDegree_pos t1
  clear mvPolynomialInProof_5
  generalize minpoly ℤ θ = f at tendstoGtAtTop r1 fd aevalMemSubmodule finsuppAntidiagIffDegree evalIdentity_4
  obtain ⟨c₁, c1, h1⟩ := adjoinMembership_2 (A 4 R) f (factorialBound factorialBoundIdentity) (up fd) (aevalEquivEqMinpoly factorialBoundIdentity finsuppAntidiagIffDegree fd aevalMemSubmodule) finsuppAntidiagIffDegree evalIdentity_4
  replace c1 : c₁ ≤ A 34 R := c1.trans_eq PureShimuraBounds.ValInvImpTheory.addIdentity_4
  obtain ⟨T, ArithmeticActionSpanBoundCondition, submoduleInProof_51, traceEqZero, normLeC⟩ : ∃ T ≤ A 4 R, f.natDegree ≤ T ∧ (∀ i, |f.coeff i| ≤ T) ∧ ∀ z : ℂ, aeval z f = 0 → ‖z‖ + 1 ≤ T :=
    ⟨_, le_rfl, up fd, aevalEquivEqMinpoly factorialBoundIdentity finsuppAntidiagIffDegree fd aevalMemSubmodule, fun z e => by
      have u := (PureShimuraBounds.K.ForAllDataInProof.denIsIntegral _ z (aevalMemSubmodule z e)).1
      have v : ((A 1 R + 2 : ℕ) : ℝ) ≤ A 4 R := Nat.cast_le.2 (up (PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity le_rfl (coeffEqSupport factorialBoundIdentity (by decide))))
      push_cast at v
      linarith⟩
  obtain ⟨N₁, N2, submoduleMatrix, sk⟩ : ∃ N₁ ≤ A 4 R, 0 < N₁ ∧ ∀ z ∈ K, PureShimuraBounds.IsAlgebraicSubringCondition (A 2 R) z → mvPowerSeries_3 K N₁ z :=
    ⟨_, PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity le_rfl (coeffEqSupport factorialBoundIdentity (by decide))), Nat.factorial_pos (A 2 R + 1),
      fun z m h => ⟨m, ((kf _ (factorialBound factorialBoundIdentity)).2.2.1 z h).2⟩⟩
  have h2 := fun i j => And.intro (sk _ (k1Impl i j).1 (PureShimuraBounds.submoduleInProof_11.submoduleCardGt sd subIffAsIdeal.2 i j).1) (sk _ (k1Impl i j).2 (PureShimuraBounds.submoduleInProof_11.submoduleCardGt sd subIffAsIdeal.2 i j).2)
  have h3 := fun τ τ' : K ≃ₐ[ℚ] K => (sk _ (inv_mem (sub_mem (τ θ).2 (τ' θ).2))
    (PureShimuraBounds.AckLeAckLtAckRightTheory.subringFderivIdentity (PureShimuraBounds.submoduleInProof_11.cardGtFactorialBound factorialBoundIdentity (aevalMemSubmodule _ (tendstoGtAtTop τ).2) (aevalMemSubmodule _ (tendstoGtAtTop τ').2)))).2.1
  obtain ⟨e₀, subalgebraInProof_4, he₀⟩ : ∃ e ≤ A 35 R, (1 + N₀ * N₁ + 1) * c₁ = e := ⟨_, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, rfl⟩
  obtain ⟨e₂, E2, he₂⟩ : ∃ e ≤ A 40 R, e₀ + ((T + 1) * T + e₀ * T + (T + e₀ + 1)) + 1 = e := ⟨_, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, rfl⟩
  refine ⟨((T + 1) * T + e₂ * T + (2 + e₂) + 2 + N₁ + 2 + 2 + (D.n + 1)) * s.length, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun Z N z n0 n1 => ?_⟩
  have b1Impl : N₀ * N₁ < 2 ^ (N₀ * N₁) := Nat.lt_two_pow_self
  obtain ⟨l, a₀, l1, l2Impl, expLeNorm, a1, a2, a3⟩ := h1 (Z + N₀ * N₁) (N * (N₀ * N₁) : ℕ) (by omega) (by positivity) (by
    rw [Nat.abs_cast, pow_add]; exact_mod_cast Nat.mul_le_mul n1 b1Impl.le)
  rw [Int.natCast_dvd_natCast] at expLeNorm
  obtain ⟨a, tMembership, a4Impl, ackBound_2⟩ := tLeNatAbs submoduleInProof_51 traceEqZero z (e := e₀) (x := a₀) (by
    rw [← Int.natCast_natAbs] at a1
    rw [← he₀, pow_mul]
    exact le_trans (by exact_mod_cast a1) (Nat.pow_le_pow_left (primrecEqAdd z (pow_one Z).ge (mulIdentity_5 z (N₀ * N₁))) c₁)) a2
  rw [he₂] at a4Impl
  replace a3 := a3.trans ackBound_2
  have hs : ∀ w : ℂ, aeval w f = 0 → 1 ≤ ‖a - w‖ ∧ ‖a - w‖ ≤ (2 * a.natAbs : ℕ) := fun w e => by
    have u := normLeC w e
    have v : (T : ℝ) ≤ a.natAbs := Nat.cast_le.2 tMembership
    have x : ‖(a : ℂ)‖ = a.natAbs := by rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨by linarith [norm_sub_norm_le (a : ℂ) w], by linarith [norm_sub_le (a : ℂ) w]⟩
  replace a2 : f.eval a ≠ 0 := fun e => by
    have := (hs a ((aeval_algebraMap_apply_eq_algebraMap_eval a f).trans (by rw [e, map_zero]))).1
    rw [sub_self, norm_zero] at this
    exact this.not_gt one_pos
  clear a1 ackBound_2
  obtain ⟨m₀, hm⟩ : ∃ m₀, (f.eval a).natAbs * (2 * a.natAbs) = m₀ := ⟨_, rfl⟩
  have m0 : 0 < m₀ := hm ▸ mul_pos (Int.natAbs_pos.2 a2) (by omega)
  obtain ⟨O, oneMemPow, powBoundInProof, oneBound⟩ := mvPolynomialIffValuation l1
  have v1 := powBoundInProof N₁ fun d => expLeNorm ((d.mul_left _).mul_left _)
  have io : ∀ (σ : ℂ ≃+* ℂ) (x : ℂ), IsIntegral ℤ (N₁ * x) → σ x ∈ O := fun σ x h => (O.valuation_le_one_iff _).1 (by
    simpa [v1] using (O.valuation_le_one_iff _).2 (oneBound _ (h.map σ.toRingHom.toIntAlgHom)))
  have psImpl : ∀ σ : ℂ ≃+* ℂ, D.natDegreeNeEval_2 y ∈ algebraMapLeMul _ (O.toSubring.comap σ.toRingHom) ∧ D.pm y ∈ algebraMapLeMul _ (O.toSubring.comap σ.toRingHom) :=
    fun σ => ⟨iffSubringMulMem.2 fun i j => io σ _ (h2 i j).1.2.1, iffSubringMulMem.2 fun i j => io σ _ (h2 i j).2.2.1⟩
  obtain ⟨τ₀, h0⟩ := r1 O a (by
    obtain ⟨b, e⟩ := a3
    rw [e, Int.cast_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (intCast_mem _ b))).trans_lt oneMemPow)
  have q0 : 0 < m₀ * 2 * N₁ * 2 * 2 * (D.n + 1) := by positivity
  have zilberPinkConjectureEqToL : m₀ ∣ m₀ * 2 * N₁ * 2 * 2 * (D.n + 1) := ⟨2 * N₁ * 2 * 2 * (D.n + 1), by ring⟩
  refine ⟨l, (m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length, O, l1, by have := mul_pos inlInr_2 submoduleMatrix; omega, fun d => expLeNorm (d.mul_right _),
    dvd_pow ((hm ▸ (Int.natCast_dvd.1 a3).mul_right _ : l ∣ m₀).trans zilberPinkConjectureEqToL) (k2Impl 1).exists.choose.pos.ne', pow_pos q0 _,
    (Nat.pow_le_pow_left (inrGtEqMatrix (inrGtEqMatrix (inrGtEqMatrix (inrGtEqMatrix (inrGtEqMatrix (hm.ge.trans (inrGtEqMatrix (evalLePow_3 submoduleInProof_51 traceEqZero z a4Impl) (inrGtEqMatrix (mulIdentity_5 z 2) a4Impl))) (mulIdentity_5 z 2)) (mulIdentity_5 z _)) (mulIdentity_5 z 2))
      (mulIdentity_5 z 2)) (mulIdentity_5 z _)) _).trans_eq (pow_mul ..).symm, oneMemPow,
    powBoundInProof _ fun d => expLeNorm ((d.mul_right _).mul_left _), fun σ => ?_⟩
  obtain ⟨τ, hτ⟩ := submoduleInProof_2 σ
  obtain ⟨i₀, i1Impl, i2Impl⟩ := k2Impl τ
  obtain ⟨π, hπ⟩ : ∃ π : ℂ, π = a - (τ⁻¹ * τ₀) θ := ⟨_, rfl⟩
  have p1 : π ∈ K := hπ ▸ sub_mem (intCast_mem _ a) (SetLike.coe_mem _)
  have p2 : IsIntegral ℤ π := hπ ▸ (isIntegral_intCast a).sub (tendstoGtAtTop _).1
  obtain ⟨ρ, p3Impl, primrecGtPair⟩ : ∃ ρ : ℂ, IsIntegral ℤ ρ ∧ ((f.eval a).natAbs : ℂ) = π * ρ := by
    obtain ⟨ρ, e⟩ := sub_dvd_eval_sub (a : integralClosure ℤ ℂ) ⟨_, (tendstoGtAtTop (τ⁻¹ * τ₀)).1⟩ (f.map (Int.castRingHom _))
    obtain ⟨u, hu⟩ := Int.dvd_natAbs.2 (dvd_refl (f.eval a))
    have z : eval (⟨_, (tendstoGtAtTop (τ⁻¹ * τ₀)).1⟩ : integralClosure ℤ ℂ) (f.map (Int.castRingHom _)) = 0 :=
      (eval_map_algebraMap f _).trans (Subtype.ext ((aeval_algHom_apply (integralClosure ℤ ℂ).val _ f).symm.trans (tendstoGtAtTop _).2))
    rw [eval_intCast_map, z, sub_zero] at e
    exact ⟨ρ * u, ρ.2.mul (isIntegral_intCast u), by
      rw [← Int.cast_natCast, hu, Int.cast_mul, ← mul_assoc, hπ]; exact congrArg (· * _) (congrArg Subtype.val e)⟩
  have hAlgebraMapNeZero_2 : π ≠ 0 := left_ne_zero_of_mul (primrecGtPair ▸ Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 a2))
  have cjImpl : ∀ (σ' : ℂ ≃+* ℂ) (τ' : K ≃ₐ[ℚ] K), (∀ a : K, σ' a = τ' a) → σ' π = a - (τ' * (τ⁻¹ * τ₀)) θ := fun σ' τ' h => by
    rw [hπ, map_sub, map_intCast, h]; rfl
  have hMulBound_43 : mvPowerSeries_3 K m₀ π ∧ mvPowerSeries_3 K m₀ π⁻¹ := by
    have hh : ∀ σ' : ℂ ≃+* ℂ, 1 ≤ ‖σ' π‖ ∧ ‖σ' π‖ ≤ (2 * a.natAbs : ℕ) := fun σ' => (submoduleInProof_2 σ').elim fun τ' h => by
      rw [cjImpl σ' τ' h]
      exact hs _ (tendstoGtAtTop _).2
    refine ⟨mvPowerSeries_3.up ⟨p1, (isIntegralInProof_16 _).mul p2, fun σ' => (hh σ').2⟩ (hm ▸ dvd_mul_left _ _) m0,
      mvPowerSeries_3.up (D := (f.eval a).natAbs) ⟨inv_mem p1, by rwa [primrecGtPair, mul_right_comm, mul_inv_cancel₀ hAlgebraMapNeZero_2, one_mul], fun σ' => ?_⟩
        (hm ▸ dvd_mul_right _ _) m0⟩
    rw [map_inv₀, norm_inv]
    exact (inv_le_one_of_one_le₀ (hh σ').1).trans (Nat.one_le_cast.2 (Int.natAbs_pos.2 a2))
  have cc' : ∀ a b (σ σ' : ℂ ≃+* ℂ), Commute ((evalGtIdentity D y a).map σ) ((evalGtIdentity D y b).map σ') := fun a b σ σ' =>
    (congrArg (Commute · _) (Matrix.ext fun i j => σ'.apply_symm_apply _)).mp
      ((commuteInProof_21 b (commuteInProof_11 c (σ.trans σ'.symm) a)).map σ'.mapMatrix)
  have lieLeNorm := mvPolynomialEqRange (cc' π π⁻¹) fun σ => (map_mul σ.mapMatrix _ _).symm.trans (by rw [(powIdentityCharZero c.1 hAlgebraMapNeZero_2).2, map_one])
  have grpOverEqSpan : ∀ b, b = π ∨ b = π⁻¹ → ∃ g, (SubalgebraEndFilterRelData D ((m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length) g ∧
      ∀ i j, mvPowerSeries_3 K ((m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length) (idealEqFinrank g i j)) ∧ valuationStrictBound D g y = y ∧
      idealEqFinrank g = (s.map fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y b).map σ).prod ∧ ∀ H, H = ((s.eraseIdx i₀).map fun σ : ℂ ≃+* ℂ =>
        (evalGtIdentity D y b).map σ).prod → H ∈ algebraMapLeMul _ O.toSubring ∧ idealEqFinrank g = (evalGtIdentity D y b).map σ * H := fun b hb => by
    have subIsSymm : ∀ P : ℂ → Prop, P π → P π⁻¹ → P b ∧ P b⁻¹ := fun P p q => by
      obtain rfl | rfl := hb
      exacts [⟨p, q⟩, ⟨q, (inv_inv π).symm ▸ p⟩]
    have wittVector_5 := subIsSymm (· ∈ K) p1 (inv_mem p1)
    obtain ⟨g, g1, g2, continuousLinearMapInProof⟩ := k3 b wittVector_5.1 (subIsSymm (· ≠ 0) hAlgebraMapNeZero_2 (inv_ne_zero hAlgebraMapNeZero_2)).1
    have matrixOfApply := subIsSymm (mvPowerSeries_3 K m₀) hMulBound_43.1 hMulBound_43.2
    have m1 := prodInProof_4 (s.map fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y b).map σ)
      (List.forall_mem_map.2 fun σ' _ i j => elimIsIntegral σ' (leRflMatrix_3 matrixOfApply.1 matrixOfApply.2 h2 m0 submoduleMatrix i j))
    rw [List.length_map, ← continuousLinearMapInProof] at m1
    refine ⟨g, ⟨⟨g1, fun i j => (denContainsSpecialLinear (pow_pos q0 _) (m1 i j)).1⟩, m1⟩, g2, continuousLinearMapInProof,
      fun H e => ⟨e ▸ list_prod_mem (List.forall_mem_map.2 fun σ' m => ?_), ?_⟩⟩
    · obtain ⟨i, p, ne, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 m
      obtain ⟨τ', h'⟩ := submoduleInProof_2 s[i]
      have d : (τ₀ θ : ℂ) - (τ' * (τ⁻¹ * τ₀)) θ ≠ 0 := fun e => ne (congrArg Fin.val (i2Impl ⟨i, p⟩ (by
        rwa [show τ = τ' from mul_right_cancel ((mul_inv_cancel_left τ τ₀).trans (t2 (sub_eq_zero.1 e)))])))
      have u : O.valuation (s[i] π) = 1 := by
        have u1 := (O.valuation_le_one_iff _).2 (io (.refl ℂ) _ (h3 τ₀ (τ' * (τ⁻¹ * τ₀))))
        have primrecGtUnpair := ((O.valuation_le_one_iff _).2 (oneBound _ ((tendstoGtAtTop τ₀).1.sub (tendstoGtAtTop (τ' * (τ⁻¹ * τ₀))).1))).antisymm
          ((inv_le_one₀ (O.valuation.pos_iff.2 d)).1 ((map_inv₀ _ _).symm.trans_le u1))
        rw [cjImpl _ _ h', ← sub_add_sub_cancel _ (τ₀ θ : ℂ), O.valuation.map_add_eq_of_lt_right (h0.trans_eq primrecGtUnpair.symm), primrecGtUnpair]
      have w := subIsSymm (· ∈ O.toSubring.comap s[i].toRingHom) ((O.valuation_le_one_iff _).1 u.le)
        ((O.valuation_le_one_iff _).1 ((congrArg _ (map_inv₀ s[i] π)).trans_le (by rw [map_inv₀, u, inv_one])))
      exact iffSubringMulMem.2 fun i j => (iffSubringMulMem.1 (addMemSubMemMem w.1 w.2 (psImpl _).1 (psImpl _).2) i j :)
    · rw [idealEqFinrank, continuousLinearMapInProof, e, ← (((List.getElem_cons_eraseIdx_perm i₀.2).map _).prod_eq' (List.pairwise_map.2
        (List.pairwise_of_forall (cc' b b)))), List.map_cons, List.prod_cons]
      exact congrArg (· * _) (Matrix.ext fun i j => (i1Impl ⟨_, iffSubringMulMem.1 (addMemSubMemMem (S := K.toSubring) wittVector_5.1 wittVector_5.2
        (iffSubringMulMem.2 fun i j => (k1Impl i j).1) (iffSubringMulMem.2 fun i j => (k1Impl i j).2)) i j⟩).trans (hτ _).symm)
  obtain ⟨g, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := grpOverEqSpan π (.inl rfl)
  obtain ⟨g', f1, -, f3Impl, f4⟩ := grpOverEqSpan π⁻¹ (.inr rfl)
  obtain rfl : g⁻¹ = g' := inv_eq_right_inv (map_injective (Rat.cast_injective (α := ℂ)) (((map_mul
    (Rat.castHom ℂ).mapMatrix g g').trans ((congrArg₂ _ continuousLinearMapInProof f3Impl).trans (lieLeNorm s))).trans (map_one (Rat.castHom ℂ).mapMatrix).symm))
  refine ⟨g, ⟨g1.1, f1.1, fun t h => funext fun i => Rat.cast_injective (α := ℂ) (((Rat.castHom ℂ).map_mulVec g t i).trans
    (congrFun (?_ : idealEqFinrank g *ᵥ _ = Rat.castHom ℂ ∘ t) i))⟩, g2, g1.2, fun v u => continuousLinearMapInProof ▸ prodIdentity_95 q0 (hMulBound_43.1.up zilberPinkConjectureEqToL q0) (hMulBound_43.2.up zilberPinkConjectureEqToL q0) u s,
      continuousLinearMapInProof ▸ Commute.list_prod_left _ _ (List.forall_mem_map.2 fun σ' _ => commuteInProof_11 c σ' π), ?_, π, _, (subgroupInProof_2 _ rfl).1, _, (f4 _ rfl).1, hAlgebraMapNeZero_2, by
      rwa [cjImpl σ τ hτ, mul_inv_cancel_left], lieLeNorm _, (subgroupInProof_2 _ rfl).2.trans (Commute.list_prod_right _ _
        (List.forall_mem_map.2 fun σ' _ => cc' π π σ σ')).eq, (f4 _ rfl).2, iffSubringMulMem.2 fun i j => (iffSubringMulMem.1 (psImpl σ).1 i j :),
          iffSubringMulMem.2 fun i j => (iffSubringMulMem.1 (psImpl σ).2 i j :)⟩
  · have z : evalGtIdentity D y π *ᵥ (Rat.castHom ℂ ∘ t) = Rat.castHom ℂ ∘ t := by
      rw [addMulVecSubMulVecEq π (s := 0) (by
        rw [homogeneousComponentEqBind, smul_mulVec, show Rat.castHom ℂ ∘ t = comapIdentity (isAdicCompleteIdeal t) from funext fun i => (ofReal_ratCast _).symm, comapIdentityEqOfRealHom,
          ← comapIdentityEqOfReal, h y c.1, zero_smul]
        exact funext fun _ => mul_zero _)]
      simp [subMemSubmodule]
    rw [continuousLinearMapInProof]
    refine List.prod_induction (fun M => M *ᵥ _ = Rat.castHom ℂ ∘ t) (fun M M' p q => by rw [← mulVec_mulVec, q, p])
      (one_mulVec _) (List.forall_mem_map.2 fun σ _ => funext fun i => ?_)
    have := σ.toRingHom.map_mulVec (evalGtIdentity D y π) (Rat.castHom ℂ ∘ t) i
    rw [z, show σ.toRingHom ∘ Rat.castHom ℂ ∘ t = Rat.castHom ℂ ∘ t from funext fun j => map_ratCast σ _] at this
    exact this.symm.trans (map_ratCast σ _)
  · rw [continuousLinearMapInProof]
    generalize s = s'
    induction s' with
    | nil => exact (congrArg _ (map_one _)).mpr Module.End.isSemisimple_id
    | cons σ s' ih =>
      rw [List.map_cons, List.prod_cons, map_mul]
      exact .mul_of_commute ((Commute.list_prod_right _ _ (List.forall_mem_map.2 fun σ' _ => cc' π π σ σ')).map _)
        (endIsSemisimple c.1 π σ) ih

theorem submoduleInProof_482 (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) (kf : PureShimuraBounds.submoduleInProof_11.ContainsSpecialLinearIsGalois) (adjoinMembership_2 : PureShimuraBounds.submoduleInProof_11.MvPolynomialCardCondition_6) : PureShimuraBounds.submoduleInProof_11.SubringComapIdentityCondition := fun D R y N₀ sd subIffAsIdeal inlInr_2 hRBound_3 => by
  have factorialBoundIdentity := sd.1
  have c := subIffAsIdeal.1
  obtain ⟨⟨_, rk, -⟩, _, -, θ, t0, t1, t2⟩ := kf R factorialBoundIdentity
  have arithmeticSchemeSetting : θ ∈ PureShimuraBounds.submoduleInProof_11.FractionRingMvPolynomialCarrier R := t2 ▸ IntermediateField.mem_adjoin_simple_self ℚ θ
  obtain ⟨c₀, c0, h⟩ := commuteIdentity_4 auImpl kf adjoinMembership_2 sd subIffAsIdeal inlInr_2 hRBound_3 rk (IntermediateField.subset_adjoin _ _ (monicXPowAddCTwoNeZero factorialBoundIdentity))
    (fun i => IntermediateField.subset_adjoin _ _ (PureShimuraBounds.K.P.algebraMapIff_2 ofRealHom (subIffAsIdeal.2 (i, ())))) ⟨θ, arithmeticSchemeSetting⟩
    (PureShimuraBounds.K.P.memLiftsLiftsIffCoeffLifts (algebraMap _ ℂ) t0) ((isIntegral_algebraMap_iff (B := ℂ)).1 t1) fun τ τ' e => AlgEquiv.coe_algHom_injective
      (IntermediateField.algHom_ext_of_eq_adjoin ℚ t2.symm fun x m => by obtain rfl := m; exact Subtype.ext e)
  obtain ⟨-, q, O, -, -, -, -, q0, q1Impl, -, -, h'⟩ := h 2 1 le_rfl one_pos (by norm_num)
  obtain ⟨α, g1, g2, continuousLinearMapInProof, -, decayLog, s, π, H, h1, H', h2, hAlgebraMapNeZero_2, p1 : O.valuation π < 1, i, e : _ = H * evalGtIdentity D y π, -⟩ := h' (.refl ℂ)
  have q2Impl : q ≤ A 61 R := q1Impl.trans (PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity (coeffEqSupport factorialBoundIdentity (by decide)) c0)
  have dg : ∀ v (μ : ℂ), idealEqFinrank α *ᵥ v = μ • v → ∀ σ : ℂ ≃+* ℂ, ComapIdentityIsGaloisCondition D y (σ ∘ v) := fun v μ b σ =>
    appIdentity_4 c.1 h1 h2 i e decayLog hAlgebraMapNeZero_2 p1 (μ := σ μ) (funext fun j => by
      have := σ.toRingHom.map_mulVec (idealEqFinrank α) v j
      rw [b, show (idealEqFinrank α).map σ.toRingHom = idealEqFinrank α from Matrix.ext fun i j => map_ratCast σ _] at this
      exact this.symm.trans (map_mul σ _ _))
  refine ⟨α, ⟨q, up q2Impl, q0, g1⟩, fun i j => PureShimuraBounds.AckLeAckLtAckRightTheory.subringMono ((denContainsSpecialLinear q0 (continuousLinearMapInProof i j)).2 factorialBoundIdentity q2Impl) (monotoneIterateOfIdLeLtAckRightLe (by decide)),
    ⟨g1.1.1, g2, s.iSup_eigenspace_eq_top, O, _, (one_lt_inv₀ (O.valuation.pos_iff.2 hAlgebraMapNeZero_2)).2 p1, fun v μ v0 a b =>
      (polynomialMvPolynomial_3 h1 h2 i v0 (inv_ne_zero hAlgebraMapNeZero_2) (by rw [← congrArg (evalGtIdentity D y π *ᵥ ·) a, mulVec_mulVec, (mulEqAdd_51 c.1 π).2.1, smul_mulVec, a])
        (e ▸ b)).trans (map_inv₀ _ _)⟩, c₀, up c0, fun Z N z n0 n1 => ?_⟩
  obtain ⟨l, q, O, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7, ackBound_5, h⟩ := h Z N z n0 n1
  refine ⟨l, q, O, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7, ackBound_5, fun σ => ?_⟩
  obtain ⟨g, g1, g2, -, subgroupInProof_2, -, -, π, H, h1, H', h2, -, p1, -, e1, e2, p, q⟩ := h σ
  have smImpl : ∀ (b : ℂ) (M : FlipCondition D.n ℂ), σ.mapMatrix (b • M) = σ b • σ.mapMatrix M := fun b M =>
    Matrix.ext fun i j => map_mul σ _ _
  have k1Impl := congrArg σ.mapMatrix (mulEqAdd_51 c.1 π).1
  have k2Impl := congrArg σ.mapMatrix (mulEqAdd_51 c.1 π⁻¹).2.2
  simp only [map_mul, map_add, map_sub, map_one, smImpl, inv_inv] at k1Impl k2Impl
  simp only [RingEquiv.mapMatrix_apply] at k1Impl k2Impl
  refine ⟨g, g1, ⟨g2, fun v μ b => subgroupInProof_2 v (dg v μ b)⟩, fun i j => ⟨?_, ?_⟩⟩
  · rw [e1, mul_assoc, k1Impl, mul_smul_comm, Matrix.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (iffSubringMulMem.1 (mul_mem h1 p) i j))).trans_lt p1
  · rw [e2, ← mul_assoc, k2Impl]
    exact iffSubringMulMem.1 (mul_mem (add_mem (mulMemSubringMem ((O.valuation_le_one_iff _).1 p1.le) q)
      (sub_mem (sub_mem (one_mem _) p) q)) h2) i j

end PureShimura.HeckeWronskians.PairwiseOfForallProdEqTheory
