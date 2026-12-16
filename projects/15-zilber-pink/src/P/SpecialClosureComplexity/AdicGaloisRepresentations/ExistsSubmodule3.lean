import P.SpecialClosureComplexity.AdicGaloisRepresentations.DetBound
import P.SpecialClosureComplexity.AdicGaloisRepresentations.PowMemIdeal
import P.SpecialClosureComplexity.AdicGaloisRepresentations.CenterInvariant
import P.SpecialClosureComplexity.AdicGaloisRepresentations.SeparableCommute
import P.SpecialClosureComplexity.AdicGaloisRepresentations.LogBound

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.GaloisRepresentations.B1Impl
open Matrix PureShimura.L PureShimura.LT PureShimura.LT.A.K PureShimura.SpecialClosureComplexity.R PureShimura.AdicIndexBounds Polynomial
open Algebra (adjoin)
open InvariantKernel (matrixInProof_8)
open SpecialClosureComplexity.MaxStepsIsLeTheory (HFCondition)
theorem existsSubmodule_28 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (algebraMapIdentity_3 : CenLieCondition) (D : Dt) (hn : D.n ≤ submoduleInProof_30) (hk : (isKillingDistinct D.L ℤ).det.natAbs ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 9 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.sizedMatrixEvalGt_3 D c := by
  classical
  obtain ⟨-, E, e1, e2, e3Impl, e4⟩ := algebraMapIdentity_3 D
  have hc : ∀ T, (isKillingDistinct D.L ℤ).det.natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n) ≤ (T + 2) ^ ((isKillingDistinct D.L ℤ).det.natAbs + (D.n + 2 * D.n * D.n)) := fun T => by
    rw [pow_add, pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by nlinarith) _) _))
  refine ⟨(isKillingDistinct D.L ℤ).det.natAbs + (D.n + 2 * D.n * D.n), by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun x hx η N N' q h k cm ⟨p, u, A, _, a, _⟩ p' i => ?_⟩
  obtain ⟨dg, z⟩ := normLeN hx h k u
  obtain ⟨f, f1, f2, f3Impl, f4, f5⟩ := z N' i
  obtain ⟨d, d0, d1, d2⟩ := valuationBound_5 f1 f2 f4 f5
  refine ⟨(zMemSpectrum dg).1, (isKillingDistinct D.L ℤ).det.natAbs * (N ^ D.n * d), mul_pos (PureShimuraBounds.ValInvImpTheory.detPos_3 D)
    (mul_pos (pow_pos (Nat.pos_of_mul_pos_right p) _) d0), le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left
      le_self_add _) (d1.trans (by have := Nat.le_add_left N' N; gcongr)))) (hc (N + N')), fun v o π m id a' b' => ?_⟩
  rw [← mul_one π, ← e2, Finset.mul_sum, Finset.smul_sum, Matrix.sum_apply]
  refine logBound_12 _ zero_le_one fun ε r => ?_
  obtain ⟨ψ, g⟩ : ∃ ψ : ℂ → ℂ, ∀ μ w, matrixInProof_8 η *ᵥ w = μ • w → π *ᵥ ε *ᵥ w = ψ μ • ε *ᵥ w := by
    clear id
    induction m using Algebra.adjoin_induction with
    | mem X m =>
      obtain rfl | m := m
      · exact ⟨fun μ => μ, fun μ w t => by
          rw [comapValuation (show Commute (matrixInProof_8 η) ε from (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft ℂ (matrixInProof_8 η))
            (LinearMap.mulRight ℂ (matrixInProof_8 η)))).2 (Set.image_subset_iff.2 fun ω k => (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans
              ((congrArg matrixInProof_8 (cm ω k)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))) (e3Impl.le (Submodule.subset_span r))), t, mulVec_smul]⟩
      · obtain ⟨s, t : _ = X * ε⟩ := Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap
          (LinearMap.mulRight ℂ ε))).2 (fun ε' r' => show ε' * ε ∈ Submodule.span ℂ {ε} by
            obtain rfl | k := eq_or_ne ε' ε
            · exact ((e1 _).1 r).1.symm ▸ Submodule.mem_span_singleton_self _
            · exact ((e4 _ r').2 ε r k).symm ▸ zero_mem _) (e3Impl.ge (Submodule.subset_span m)))
        exact ⟨fun _ => s, fun μ w _ => by rw [mulVec_mulVec, ← t, smul_mulVec]⟩
    | algebraMap s => exact ⟨fun _ => s, fun μ w _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨ψ + χ, fun μ w t => by
        rw [add_mulVec, a μ w t, b μ w t, Pi.add_apply, add_smul]⟩
    | mul X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨χ * ψ, fun μ w t => by
        rw [← mulVec_mulVec, b μ w t, mulVec_smul, a μ w t, Pi.mul_apply, mul_smul]⟩
  obtain ⟨M, -, l⟩ := existsAdjoinCast ((N' : ℂ) • matrixInProof_8 η) fun μ => (if ψ (μ / N') = 1 then 1 else 0 : ℤ)
  rw [show π * ε = ε * M from dg.ext fun μ w t => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, l (N' * μ) w (by rw [smul_mulVec, t, smul_smul]), mulVec_smul]
    simp only [mul_div_cancel_left₀ μ (Nat.cast_ne_zero.2 p'.ne')]
    split_ifs with s
    · rw [g μ w t, s, Int.cast_one]
    · rw [Int.cast_zero, zero_smul]
      refine (smul_eq_zero.1 (?_ : (ψ μ - 1) • π *ᵥ ε *ᵥ w = 0)).resolve_left (sub_ne_zero.2 s)
      rw [sub_smul, one_smul, ← mulVec_smul, ← g μ w t, mulVec_mulVec _ π π, id, sub_self], Nat.cast_mul, ← smul_mul_smul_comm,
    Nat.cast_mul, Nat.cast_pow]
  refine valGt (fun i j => ?_) (matrixInProof_464 (dg.subringLinearMap (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _)) f1 f2 f4 (by
    rw [← matrixIdentity_676]
    exact (aeval_algHom_apply (Rat.castHom ℂ).mapMatrix.toIntAlgHom ((N' : ℚ) • η) f).trans
      ((congrArg _ f3Impl).trans (map_zero _))) d2 (fun i j => ?_) l) a' b'
  · exact natAbsIsNonarchimedean (PureShimuraBounds.ValInvImpTheory.detNatAbs_5 ((e1 ε).1 r) i j)
  · have e : (q : ℂ) * ((N : ℂ) • (N' : ℂ) • matrixInProof_8 η) i j = ((N' * A i j : ℤ) : ℂ) := by
      have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ a i j)
      simp only [SubgroupZModCondition.isAlgebraicIff, map_apply, Matrix.smul_apply, smul_eq_mul, matrixInProof_8] at this ⊢
      push_cast at this ⊢
      linear_combination -(N' : ℂ) * this
    have := existsEqNegOfNatSmul (v := v) (N' * A i j)
    rwa [← e, map_mul, o, one_mul] at this
end PureShimura.GaloisRepresentations.B1Impl
namespace PureShimura.GaloisRepresentations.B1Impl
open Matrix PureShimura.L PureShimura.LT PureShimura.LT.A.K PureShimura.SpecialClosureComplexity.R PureShimura.AdicIndexBounds
open Algebra (adjoin commute_of_mem_adjoin_self)
open SpecialClosureComplexity (adjoinFiniteDimensional aevalIdentity_2)
theorem elimGt_9 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (dimInProof_2 : F.LieValuationPrimesCondition) (D : Dt) (hn : D.n ≤ submoduleInProof_30) (hk : (isKillingDistinct D.L ℤ).det.natAbs ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 9 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.mulIdentity_169 D c := by
  refine ⟨(D.n.factorial * (D.n * (D.n * D.n) + 1) ^ D.n).factorial * (isKillingDistinct D.L ℤ).det.natAbs, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, mul_pos (Nat.factorial_pos _)
    (Int.natAbs_pos.2 fun z => detNeZero (R := ℚ) D.mem ((Int.cast_det (isKillingDistinct D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))),
    fun U y a v d N P tiImpl matrixInProof_6 coeffIffRange id p => ?_⟩
  obtain ⟨z1Impl, z2Impl⟩ := replaceMatrix dimInProof_2 D U y a tiImpl matrixInProof_6 coeffIffRange
  have σ := endIsSemisimpleOfSquarefreeAevalEq tiImpl.1 ((dimInProof_2 D _ y).2 tiImpl).2.1.ge
  obtain ⟨e, valuationLtOne_3 : diagonalFMembership D.L e _⟩ := proj (M := integralBound (aevalIdentity_2 D U)) fun w => σ.aEqZero_2
  obtain ⟨T, t1, t2⟩ := detNeSingle D.mem (matrixInProof_204 coeffIffRange.2.1)
  obtain ⟨R⟩ := valuationSubringInjective _ D.L ℂ T ⟨_, D.mem⟩ (fun s m => (t1 s m).2) t2
  have k := matrixFactorial_2 R σ valuationLtOne_3 (fun b h => sup_le_sup inf_le_left integralBoundIffColIdentity.le (z2Impl b fun s m => h s ⟨m.1, t2 (normalizerIffMul.2 fun t q =>
    Set.mem_of_eq_of_mem (z1Impl t (t1 t q).1 s m) T.zero_mem)⟩)) fun t m π q => id π (Algebra.adjoin_le
      (Set.singleton_subset_iff.2 (coeffIffRange.2.2 t m.1 (t1 t m.2).1)) q)
  have q : ∀ a b, lamNeZero_2 D.L (linearMapCompLeft _ a) (linearMapCompLeft _ b) = (a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ b : ℚ) := fun a b => by simp [linearMapCompLeft, isKillingDistinct, mulVec, dotProduct]
  have : P.map (Int.cast : ℤ → ℂ) = (N : ℂ) • e := Matrix.ext fun i j => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single j 1)
    have := σ.aEqZero_2 (sub_mem (Submodule.smul_mem _ (N : ℂ) (valuationLtOne_3.le (linearMapCompLeft _ (zeroLocusGt (Pi.single j 1))))) (qParamIff p1))
      ((integralBoundLeLinearMap (S := LinearMap.ker (subalgebraInProof_15 D.L _))).2 fun x m => show lamNeZero_2 D.L _ _ = 0 by
        rw [← valuationLtOne_3.zModIff.1 (qParamIff p1), ← mulVec_smul, ← mulVec_sub, valuationLtOne_3.2.1, valuationLtOne_3.zModIff.1 (qParamIff m), Nat.cast_smul_eq_nsmul, ← map_nsmul,
          ← map_sub, q, ← Nat.cast_smul_eq_nsmul ℚ, p2 x m, Rat.cast_zero])
    simpa [linearMapCompLeft, zeroLocusGt, mulVec, dotProduct, Pi.single_apply] using congrFun (sub_eq_zero.1 this).symm i
  rw [this, smul_comm]
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_of_le_one_right (v.ν.nonneg _) (k i j))
end PureShimura.GaloisRepresentations.B1Impl
namespace PureShimura.GaloisRepresentations.MulVecSingleOneCastInjectiveTheory
open Matrix Polynomial PureShimura.L
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open InvariantKernel (matrixInProof_8)
open AdicIndexBounds (Val matrixInProof_25)
theorem existsSubmodule_33 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (D : Dt) (sz : PureShimuraBounds.ValInvImpTheory.TotalDegreeCondition D submoduleInProof_30) (R : ∃ C ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.SubMembershipArithmeticAction_7 D C) : ∃ c ≤ PureShimuraBounds.A 12 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.logBoundFullCondition D c := by
  obtain ⟨C, _, R⟩ := R
  obtain ⟨_, hK⟩ := sz
  obtain ⟨K, _, hK⟩ : ∃ K ≤ submoduleInProof_30, ∀ i j k, (D.L.c i j k).natAbs ≤ K := ⟨_, le_rfl, hK⟩
  generalize hm : (D.n + 1) * (D.n + 1) = m
  generalize hZImpl : 2 * (D.n ^ 7 * K * C + 1) = Z
  refine ⟨(Z + 4 * m) * m, by subst hm hZImpl; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun 𝔱 x δ N o ce h totalDegreeIffEval fx => ?_⟩
  obtain ⟨d₁, b₁, ddImpl⟩ := den o h totalDegreeIffEval fx
  obtain ⟨γ, hγ, r⟩ := R x o.1
  have auImpl := ((canonicalHeights D 3).1 γ).1 hγ |>.1
  have finrankEqProd := (TorCondition.algebraicIndependentEqZero canonicalHeights injMatrix auImpl (submoduleSpanInduction o)).1
  obtain ⟨v, pj, bv⟩ := r _ _ finrankEqProd (TorCondition.mulVecLinInProof auImpl ddImpl)
  have differentiableOnIdentity : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => cenIff.1 (ce.ge q) a p
  have gi : ∀ y, algebraMapIffMul γ⁻¹ *ᵥ algebraMapIffMul γ *ᵥ y = y := fun y => by rw [mulVec_mulVec]; exact (congrArg (· *ᵥ y) (idealIdentityIdentity γ).2).trans (one_mulVec y)
  have tm : ∀ w, zeroLocusGt (γ⁻¹.1 *ᵥ v *ᵥ w) ∈ 𝔱 := fun w => by
    obtain ⟨y, p, e⟩ := (pj.2 w).1
    rw [TorCondition.castInProof, ← e]
    exact (congrArg (· ∈ 𝔱) (gi y)).mpr p
  have I : ∀ s : Finset (Fin D.n), ∃ w : MatrixMvPolynomialCondition D.n ℤ, (∀ i, |((v *ᵥ w) i : ℝ)| ≤ s.card * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ))) ∧ ∀ j ∈ s,
      ad D.L ℚ (zeroLocusGt (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1)) ∈ Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt (γ⁻¹.1 *ᵥ v *ᵥ w))} := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert j s matrixCons ih =>
      obtain ⟨w, logMax_2, subringInProof_25⟩ := ih
      obtain ⟨k, bkImpl, ackBound_6⟩ := monicEqAlgebraMap (sub_eq_zero.1 (by rw [← mulIdentity_3, differentiableOnIdentity _ (tm w) _ (tm (Pi.single j 1)), valueEqZero])) (ssImpl o ce (tm w))
        (ssImpl o ce (tm (Pi.single j 1)))
      refine ⟨w + (k : ℤ) • Pi.single j 1, fun i => ?_, ?_⟩
      · rw [mulVec_add, mulVec_smul, Finset.card_insert_of_notMem matrixCons, mulVec_single_one, Pi.add_apply, Int.cast_add, Nat.cast_succ,
          add_one_mul]
        refine (abs_add_le _ _).trans (add_le_add (logMax_2 i) ?_)
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast bkImpl) (bv i j) (abs_nonneg _) (by positivity)
      · rw [show zeroLocusGt (γ⁻¹.1 *ᵥ v *ᵥ (w + (k : ℤ) • Pi.single j 1)) = zeroLocusGt (γ⁻¹.1 *ᵥ v *ᵥ w) + (k : ℚ) • zeroLocusGt (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1) by
          rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]; ext i; simp only [zeroLocusGt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl,
          addIdentity_2, matrixMapSmulEq]
        refine Finset.forall_mem_insert _ _ _ |>.2 ⟨ackBound_6, fun i p => Algebra.adjoin_singleton_le ?_ (subringInProof_25 i p)⟩
        exact (add_mem_cancel_right (Subalgebra.smul_mem _ ackBound_6 (k : ℚ))).1 (Algebra.self_mem_adjoin_singleton ℚ _)
  obtain ⟨w, logMax_2, subringInProof_25⟩ := I Finset.univ
  have ta := tm w
  have ga : γ.1 *ᵥ γ⁻¹.1 *ᵥ v *ᵥ w = v *ᵥ w := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  generalize γ⁻¹.1 *ᵥ v *ᵥ w = a at ta ga subringInProof_25
  have al : ∀ b ∈ 𝔱, ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt a)} := fun b p => gi b ▸ AdelicGaloisAction.LeAddOneMapMonoTheory.idealBound pj finrankEqProd
    (W := (Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt a)}).toSubmodule.comap (matrixInProof_14 D.L ℚ ∘ₗ (algebraMapIffMul γ⁻¹).mulVecLin))
    (fun j => by have := subringInProof_25 j (Finset.mem_univ j); rwa [TorCondition.castInProof] at this) ⟨b, p, rfl⟩
  have zc : ofIdMapMatrix (ad D.L ℤ a) = ad D.L ℚ (zeroLocusGt a) := by
    ext i j; change ((ad D.L ℤ a i j : ℤ) : ℚ) = _; simp [ad, zeroLocusGt, Matrix.sum_apply, -zsmul_eq_mul]
  obtain ⟨g, G, e⟩ := aevalEqZero_35 (R := D.n ^ 7 * K * (C * d₁ ^ 2) + 1) (zc ▸ (Matrix.isIntegral _).map ofIdMapMatrix) (ssImpl o ce ta) fun z u ne e => by
    rw [show matrixInProof_8 (ad D.L ℚ (zeroLocusGt a)) = ad D.L ℂ fun i => a i by ext i j; simp [matrixInProof_8, ad, zeroLocusGt, Matrix.sum_apply]] at e
    have e' : idealIdentity ℂ γ *ᵥ _ = idealIdentity ℂ γ *ᵥ _ := congrArg (idealIdentity ℂ γ *ᵥ ·) e
    rw [mulVec_mulVec, idealIdentityIdentity_3 auImpl, ← mulVec_mulVec, mulVec_smul, show idealIdentity ℂ γ *ᵥ (fun i => (a i : ℂ)) = fun i => ((v *ᵥ w) i : ℂ) by
      rw [← ga]; ext i; simp [mulVec, dotProduct]] at e'
    refine (tBound (Y := D.n * (D.n * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ)) * K)) (by positivity) (fun i j => ?_) (fun z => ne ?_) e').trans ?_
    · rw [ad, Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (D.n * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ)) * K : ℝ) fun k _ => ?_).trans_eq
        (by simp))
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.map_apply, Complex.norm_intCast, Complex.norm_intCast]
      refine mul_le_mul (by simpa using logMax_2 k) ?_ (abs_nonneg _) (by positivity)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hK k i j
    · rw [← one_mulVec u, ← (idealIdentityIdentity γ).2, ← mulVec_mulVec, z, mulVec_zero]
    · push_cast; linarith
  obtain ⟨k, F, s, e'⟩ := G.pNeNatDegree 0 (by rw [Int.cast_zero, norm_zero]; positivity)
  obtain ⟨d, d0, d1, u, u', e1⟩ := F.metricStrictBound (Nat.succ_pos _)
  have B : 2 * (D.n ^ 7 * K * (C * d₁ ^ 2) + 1) ≤ (N + 2) ^ (Z + 4 * m) := by
    have a1 : d₁ ^ 2 ≤ (N + 2) ^ (4 * m) := (Nat.pow_le_pow_left (b₁.trans (Nat.pow_le_pow_left
      (show 2 * N ≤ (N + 2) ^ 2 by nlinarith) _)) 2).trans_eq (by rw [hm, ← pow_mul, ← pow_mul]; congr 1; omega)
    have a2 : Z ≤ (N + 2) ^ Z := (Nat.lt_pow_self (by omega)).le
    have a3 := Nat.mul_le_mul_left (D.n ^ 7 * K) (Nat.mul_le_mul_right (d₁ ^ 2) (le_refl C))
    have a4Impl := Nat.pow_pos (n := 2) ddImpl.1
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul a2 a1)
    rw [← hZImpl]; nlinarith
  refine ⟨a, _, d, fun b => ⟨⟨differentiableOnIdentity _ ta b, fun z => ce.le (cenIff.2 fun y p => ?_)⟩, al b⟩, ⟨F.finsuppAntidiagIffDegree, F.dg, by simp, ?_, fun z p => ?_⟩,
    d0, d1.trans ?_, Ideal.mem_span_pair.2 ⟨u, u', e1⟩⟩
  · obtain ⟨q, e⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ _).le (al y p)
    have e : aeval (ad D.L ℚ (zeroLocusGt a)) q = ad D.L ℚ y := e
    have a1 := ev ((differentiableOnIdentity _ ta y p).trans (zero_smul ℚ y).symm) q
    have a2 := ev (z.trans (zero_smul ℚ b).symm) q
    rw [e] at a1 a2
    obtain h0 | rfl := smul_eq_zero.1 (a1.symm.trans (valueEqZero_5 y))
    · rw [a2, h0, zero_smul]
    · rw [valueEqZero, zero_mulVec]
  · refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ((aeval_algHom_apply ofIdMapMatrix _ _).symm.trans (Eq.trans ?_ (map_zero ofIdMapMatrix).symm))
    rw [zc, e', map_mul, e, zero_mul]
  · refine (F.rtImpl z (aeval_eq_zero_of_mem_rootSet p)).trans (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ two_pos).trans (B.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by rw [← hm]; positivity))))))
  · rw [hm, pow_mul]; exact Nat.pow_le_pow_left B m
end PureShimura.GaloisRepresentations.MulVecSingleOneCastInjectiveTheory
namespace PureShimura.GaloisRepresentations
open Matrix
open Polynomial SpecialClosureComplexity.MaxStepsIsLeTheory PureShimura.L
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
theorem existsSubmodule_52 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (D : Dt) (hn : D.n ≤ submoduleInProof_30) (submoduleInProof_688 : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.addBoundEvalGt (1 + D.n + D.n) c) : ∃ c ≤ PureShimuraBounds.A 12 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.logBoundFullCondition_2 D c := by
  obtain ⟨c, _, submoduleInProof_688⟩ := submoduleInProof_688
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, he2Impl⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨c + e1 + e2 * D.n, by subst he2Impl he1; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun 𝔱 x B a f d gam_3 hT => ?_⟩
  set ι := Int.castRingHom ℂ
  set matrixInProof_985 := ad D.L ℤ a
  set castInProof_2 := matrixInProof_985.map ι
  have q1Impl : ad D.L ℚ (zeroLocusGt a) = isAlgebraicIff matrixInProof_985 := (GaloisActionOnPoints.CosAddSinAddTheory.algebraMapIdentity_2 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (zeroLocusGt a)).map (Rat.cast : ℚ → ℂ) = castInProof_2 := q1Impl ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := gam_3.1
  have H : AdelicGaloisAction.HdImpl D x (zeroLocusGt a) := by
    show ad D.L ℝ x *ᵥ isAdicCompleteIdeal (zeroLocusGt a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ isAdicCompleteIdeal (zeroLocusGt a) = 0) ?_ ?_ ?_ ?_ gam_3.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [mulVecDotProductEq, matrixIdentity_12, matrixIdentity_8, show ad D.L ℚ (zeroLocusGt a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [isAdicCompleteIdeal]
    · rw [valueEqZero, zero_mulVec]
    · intro y z _ _ hy hz; rw [addIdentity_2, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [matrixMapSmulEq, smul_mulVec, hy, smul_zero]
  have addEqEnd := @ex D x hx (zeroLocusGt a) H castInProof_2 hA
  have ex' : ∀ M1Impl M2 : FlipCondition D.n ℂ, (∀ μ ∈ submoduleAddSubmonoid castInProof_2, ∀ v, castInProof_2 *ᵥ v = μ • v → M1Impl *ᵥ v = M2 *ᵥ v) → M1Impl = M2 :=
    fun M1Impl M2 hh => addEqEnd fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, s3Impl⟩ := aevalIdentity_2 matrixInProof_985
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → castInProof_2 *ᵥ v = μ • v → ‖μ‖ ≤ B := fun μ v z e => by
    have t := spanBound_5 e (f.map ι)
    rw [← aevalIdentity_7, hT.mNePolynomial.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.mNePolynomial.2.2.2.2 μ (mem_rootSet.2 ⟨hT.mNePolynomial.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have hSb : ∀ μ ∈ submoduleAddSubmonoid castInProof_2, ‖μ‖ ≤ B := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨P, q, m, z₀, u⟩ := submoduleInProof_688 (submoduleAddSubmonoid castInProof_2) B s1 s2 fun μ hμ => ⟨(s3Impl μ hμ).1, hSb μ hμ, (s3Impl μ hμ).2⟩
  obtain ⟨hNatDegreeLeN, hPc, hqs, hm0, hz₀, hq0Impl, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ submoduleAddSubmonoid castInProof_2, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [evalRingHomEqEval, Int.cast_natCast, ← u.zero (.inl rfl), sub_eq_zero]
    exact ⟨fun t => u.inj hμ (.inl rfl) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, kInProof, hMulEqOne_2, phiInProof_4, boundedDegree_142⟩ := castRingHomBound matrixInProof_985 (submoduleAddSubmonoid castInProof_2) s1 ex' _ hy0
  obtain ⟨C1, hDvdMulOfDvdLeft_3⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := hDvdMulOfDvdLeft_3 ▸ evalNormNatCast hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => hDvdMulOfDvdLeft_3 ▸ evalNormNatCast (hPc k).1 (hPc k).2 hz₀
  have distInProof_13 : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans hNatDegreeLeN) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨Bd, hEval_8⟩ : ∃ Bd : ℕ, Bd = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have hDvdMulOfDvdLeft : 0 < C1 := by rw [hDvdMulOfDvdLeft_3]; positivity
  have hDvdMulOfDvdLeft_2 : 0 < Bd := by rw [hEval_8]; positivity
  have hLeTransIdentity_4 : ρ.natAbs ≤ Bd ^ D.n := by
    have t := boundedDegree_142 Bd (by exact_mod_cast hDvdMulOfDvdLeft_2) fun μ hμ => (castRingHomLePow distInProof_13 hyc (hSb μ hμ)).trans_eq (by rw [hEval_8]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (Bd : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero hq0Impl hqz) kInProof), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have b2Impl : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have hcomapImpl : C1 ≤ (B + 2) ^ e1 := by
      rw [hDvdMulOfDvdLeft_3, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (kLePow _ _) le_rfl) (Nat.pow_le_pow_left (kLePow _ _) _)
    have hBd : Bd ≤ (B + 2) ^ e2 := by
      calc Bd = (c + 1) * (2 * C1) * (B + 1) ^ c := hEval_8
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (kLePow _ _) (Nat.mul_le_mul (by rw [pow_one]; exact b2Impl) hcomapImpl)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [he2Impl, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans hcomapImpl)) (hLeTransIdentity_4.trans (Nat.pow_le_pow_left hBd _))
      _ = _ := by rw [pow_add, pow_add, pow_mul]
  · intro l _ N hl hN hNl
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have hEvalNeHl_2 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have hEvalNeHl : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have finiteIndexInProof_15 : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have hPrimeIdentity_3 : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 hNl)
    have fN : (N : ZMod l) ≠ 0 := fun h => hPrimeIdentity_3 ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have hEvalDistinct_7 : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ hEvalNeHl
    have hEvalNeMapZero_2 : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => hEvalDistinct_7 (by rw [h, map_zero])
    obtain ⟨kkImpl, hkkImpl⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have hLogBound_46 : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * kkImpl) := by linear_combination hkkImpl
    have hu0 : (1 + N * w * kkImpl : ℤ) ≠ 0 := fun h => hEvalNeMapZero_2 (by rw [hLogBound_46, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [aevalEqEval_18]; exact Int.cast_ne_zero.2 hEvalNeMapZero_2
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have mvPolynomialInProof : aeval (0 : ℂ) (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(aevalIdentity_50 P q _ 0).1, u.zero (.inl rfl), ← (aevalIdentity_50 P q _ 0).2, inv_mul_cancel₀ n']
    obtain ⟨Is, inv, fix⟩ := topEqAlg hx H hA mvPolynomialInProof fun μ m ν m' hl2Impl => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' hl2Impl)
      rw [eval_mul, eval_mul, ← (aevalIdentity_50 P q _ 0).2] at this
      rw [(aevalIdentity_50 P q _ _).1, (aevalIdentity_50 P q _ _).1, (aevalIdentity_50 P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    set s := aeval (ad D.L ℚ (zeroLocusGt a)) (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have hJImpl : ∀ (A' : FlipCondition D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, castInProof_2 *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ submoduleAddSubmonoid castInProof_2, -μ ∈ submoduleAddSubmonoid castInProof_2 → sg μ ∈ submoduleAddSubmonoid castInProof_2) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg e1' e2' i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (addEqEnd (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : FlipCondition D.n ℤ)).map ι) fun μ m m' v k => (aevalEqCoeff_2 P 0 (e1' μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.supportMemIdeal _ (e2' μ m m')).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have submonoidInProof := hJImpl matrixInProof_985 id (fun μ v k => k) fun μ m _ => m
    have G2 := hJImpl (-matrixInProof_985) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, expInProof_149⟩ := evalEqAdd _ _ submonoidInProof N w q _ hLogBound_46 hu0 hq0Impl
    obtain ⟨H2, hH2⟩ := evalEqAdd _ _ G2 N w q _ hLogBound_46 hu0 hq0Impl
    have hs : s = ((1 + N * w * kkImpl : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • isAlgebraicIff H1) := by
      rw [← expInProof_149, ← aevalEqEval_18, ← aevalIdentity_25, ← q1Impl]
    have hs' : aeval (-ad D.L ℚ (zeroLocusGt a)) (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * kkImpl : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • isAlgebraicIff H2) := by
      rw [← hH2, ← aevalEqEval_18, ← aevalIdentity_25, q1Impl, isAlgebraicIff, isAlgebraicIff, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (matrixInProof_985.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (zeroLocusGt a)) _ = _
      rw [q1Impl]; exact aevalIdentity_25 P q _ matrixInProof_985
    generalize hu : (1 + N * w * kkImpl : ℤ) = u at hs hs' hLogBound_46 hu0
    obtain ⟨ε, hSubMemPow, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have hAlgebraMapBound_10 : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, hSubMemPow, Int.cast_mul]
    have submoduleEqM : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (zeroLocusGt a)) (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - kkImpl • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hEvalDistinct_7 ?_)
        rw [hLogBound_46, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) kkImpl)
          rwa [show u - ↑N * w * kkImpl = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [isAlgebraicIff, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hAlgebraMapBound_10]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [isAlgebraicIff, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hAlgebraMapBound_10]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [isAlgebraicIff, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, hAlgebraMapBound_10]
      have hu' : (u : ℚ) = 1 + N * w * kkImpl := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro nodeInProof _
      set SubalgebraAddBoundMatrixIdentityData := aeval matrixInProof_985 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set IsIntegralSubgroupCondition := aeval matrixInProof_985 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set MvPolynomialCarrier_3 : FlipCondition D.n ℚ := 1 - (ρ : ℚ)⁻¹ • isAlgebraicIff (V * SubalgebraAddBoundMatrixIdentityData)
      have idealQuotient_21 : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 kInProof
      have hMulEqMatrix_7 : ∀ A X : FlipCondition D.n ℤ, isAlgebraicIff A * isAlgebraicIff X = isAlgebraicIff (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have setInProof_2 : isAlgebraicIff matrixInProof_985 * MvPolynomialCarrier_3 = 0 := by
        have e : MvPolynomialCarrier_3 = (ρ : ℚ)⁻¹ • isAlgebraicIff (ρ • 1 - V * SubalgebraAddBoundMatrixIdentityData) := Matrix.ext fun i j => by
          simp only [MvPolynomialCarrier_3, isAlgebraicIff, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, hMulEqMatrix_7, phiInProof_4]
        ext i j; simp [isAlgebraicIff]
      have hcol : ∀ j, ad D.L ℚ (zeroLocusGt a) *ᵥ (fun k => MvPolynomialCarrier_3 k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun setInProof_2 i) j
        rw [q1Impl]; simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hsP : s * MvPolynomialCarrier_3 = MvPolynomialCarrier_3 := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hmem : (E.canonicalHeights_3 MvPolynomialCarrier_3 : FlipCondition D.n ℚ_[l]) *ᵥ nodeInProof ∈ flipCondition l 𝔱 := by
        have e : (E.canonicalHeights_3 MvPolynomialCarrier_3 : FlipCondition D.n ℚ_[l]) *ᵥ nodeInProof = ∑ j, nodeInProof j • SpecialClosureComplexity.submoduleMatrixProjectiveVarieties (fun k => MvPolynomialCarrier_3 k j) := funext fun i => by
          simp [mulVec, dotProduct, E.canonicalHeights_3, SpecialClosureComplexity.submoduleMatrixProjectiveVarieties, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have hMem_26 : isAlgebraicIff IsIntegralSubgroupCondition = (aeval (matrixInProof_985.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have e1' := aevalIdentity_7 (evalRingHom (q.eval 0 * N * w)) (matrixInProof_985.map C) P
        rw [show (matrixInProof_985.map C).map (evalRingHom (q.eval 0 * N * w)) = matrixInProof_985 from Matrix.ext fun i j => by simp] at e1'
        ext i j
        simp only [IsIntegralSubgroupCondition, map_sub, aeval_C, ← e1', Algebra.algebraMap_eq_smul_one, isAlgebraicIff, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, aevalEqEval_18, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have hSqImpl : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s - 1) = isAlgebraicIff IsIntegralSubgroupCondition := by
        rw [hMem_26, hs0, aevalEqEval_18, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 hEvalNeMapZero_2), one_smul]
      have hS := canonicalHeightsEqCastRingHom (l := l) hSqImpl
      rw [canonicalHeightsEqOne] at hS
      have realInProof_31 : ((ρ : ℤ) : ℚ) • (1 - MvPolynomialCarrier_3) = isAlgebraicIff (V * SubalgebraAddBoundMatrixIdentityData) := by
        simp only [MvPolynomialCarrier_3, sub_sub_cancel, smul_smul, mul_inv_cancel₀ idealQuotient_21, one_smul]
      have hP := canonicalHeightsEqCastRingHom (l := l) realInProof_31
      rw [canonicalHeightsEqOne] at hP
      have hK : V * IsIntegralSubgroupCondition * (V * SubalgebraAddBoundMatrixIdentityData) = (ρ • 1 + V * (IsIntegralSubgroupCondition - SubalgebraAddBoundMatrixIdentityData)) * (V * SubalgebraAddBoundMatrixIdentityData) := by
        calc V * IsIntegralSubgroupCondition * (V * SubalgebraAddBoundMatrixIdentityData) = V * SubalgebraAddBoundMatrixIdentityData * (V * SubalgebraAddBoundMatrixIdentityData) + V * (IsIntegralSubgroupCondition - SubalgebraAddBoundMatrixIdentityData) * (V * SubalgebraAddBoundMatrixIdentityData) := by noncomm_ring
          _ = _ := by rw [hMulEqOne_2, add_mul, smul_mul, one_mul]
      have complexInProof_15 : IsIntegralSubgroupCondition.map φ = SubalgebraAddBoundMatrixIdentityData.map φ := by
        simp only [IsIntegralSubgroupCondition, SubalgebraAddBoundMatrixIdentityData]
        rw [aevalIdentity_7, aevalIdentity_7, evalRingHomEqEval_2, evalRingHomEqEval_2, hφt]
      have hExpBound_11 : φ.mapMatrix (ρ • 1 + V * (IsIntegralSubgroupCondition - SubalgebraAddBoundMatrixIdentityData)) = φ ρ • (1 : FlipCondition D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ IsIntegralSubgroupCondition, RingHom.mapMatrix_apply φ SubalgebraAddBoundMatrixIdentityData, complexInProof_15, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have hdetImpl : ¬ (l : ℤ) ∣ (ρ • 1 + V * (IsIntegralSubgroupCondition - SubalgebraAddBoundMatrixIdentityData)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, hExpBound_11, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ finiteIndexInProof_15 e
      have hSP : (E.canonicalHeights_3 s : FlipCondition D.n ℚ_[l]) * E.canonicalHeights_3 MvPolynomialCarrier_3 = E.canonicalHeights_3 MvPolynomialCarrier_3 :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.canonicalHeights_3 MvPolynomialCarrier_3 *ᵥ nodeInProof, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact normBoundInProof_47 _ _ _ V IsIntegralSubgroupCondition (V * SubalgebraAddBoundMatrixIdentityData) _ ρ hEvalNeMapZero_2 kInProof hS hP hK hdetImpl hSP nodeInProof
end PureShimura.GaloisRepresentations
