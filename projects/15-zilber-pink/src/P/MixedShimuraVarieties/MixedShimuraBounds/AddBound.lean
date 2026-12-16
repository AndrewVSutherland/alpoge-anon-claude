import P.MixedShimuraVarieties.MixedShimuraBounds.OfModuleFiniteEqSymmApply
import P.MixedShimuraVarieties.MixedShimuraBounds.Low
import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation

set_option autoImplicit false
noncomputable section
namespace MixedShimura.PosSubmoduleEquivTendstoLocallyData
open Matrix Module PureShimura PureShimura.L PureShimura.Dt PureShimura.AdelicGaloisAction
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast rtImpl ht logDiscr_2 submoduleInProof_3 NotInPrimeSubalgebraCondition kroneckerMapTraceEnd submoduleField)
open CountGeneralPositionCondition (addLePow_3 powBoundInProof_68)

open IntermediateField in
theorem aIdentity_10 : IsAlgebraicValuationCondition_4 := fun ζ hζ => by
  have := adjoin.finiteDimensional hζ.isIntegral
  have : NumberField ℚ⟮ζ⟯ := NumberField.of_module_finite ℚ _
  obtain ⟨N, inlInr_2, h⟩ := OptimalSubvarieties.ThetaGaloisOrbits.ValuationAlgebraMapNatTraceDualData.aIdentity_10 ℚ⟮ζ⟯
  exact ⟨N, inlInr_2, fun O σ a => (((O.valuation_le_one_iff _).2 (natCast_mem O N)).lt_or_eq).imp_right fun e =>
    h O σ e a _ (mem_adjoin_simple_self _ _)⟩

theorem matrixDetMatrix (wt : kroneckerMapTraceEnd) (h0 : submoduleField) (f1 : ThetaFunctions.hcoordEach) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (oneLtLog : MvPolynomialSubgroupCondition) : SubgroupZModModelCondition_7 := by
  intro re leCiSupBddAboveRangeLe cjImpl m0 hK pt t1 t2 t3Impl univPiFinset _ _ matrixInProof_26 detMatrix S idealMembership sz D
  obtain ⟨κ, R, hR, existsIsUnitFactorial_2⟩ := fullEqSingle re leCiSupBddAboveRangeLe m0 pt t1 t2 t3Impl (S.C D)
  obtain ⟨c₁, idealMembership⟩ := idealMembership D
  obtain ⟨W, la⟩ := algebraMapMemEval wt h0 f1 aIdentity_10 cjImpl m0 hK matrixInProof_26 detMatrix sz D
  have key : ∀ j a : ℕ, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y ∈ R, ∀ y' (k₀ k : snocLast) [NumberField k₀] [NumberField k],
      (S.C D).subalgebraInProof k₀ y → k₀ ≤ k → (S.C D).subalgebraInProof k y' → ∀ b (N : ℕ), D.valuationPrimes b y → b ≤ D.subDep y → D.MatrixSubmoduleCondition b N → (N : ℝ) ≤ A ^ a →
      finrank ℚ (MatrixMvPolynomialCondition D.n ℚ) < finrank ℚ b + j → mulIdentity D (A ^ c) y y' ∨
        submoduleInProof_3 k (NotInPrimeSubalgebraCondition (rtImpl ((S.C D).θ 3 y)) (rtImpl ((S.C D).θ 3 y'))) (logDiscr_2 k₀ / A + (A + finrank ℚ k) ^ c) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ h => absurd h (not_lt.2 (Submodule.finrank_le b))⟩
    | succ j ih =>
      intro a
      obtain ⟨q, hq⟩ : ∃ q, q = (a + 1 + 1) * κ + 0 + 1 := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = W + q * 3 + 1 := ⟨_, rfl⟩
      obtain ⟨c, ih⟩ := ih (a + e * c₁)
      refine ⟨c + a + (W + q * 3 + (2 + e * c₁ + 1)), fun A A2 y hy y' k₀ k _ _ i₀ kkImpl i' b N tb lb dbImpl hN hj => ?_⟩
      obtain ⟨x, w, t, p, Q, countableAlgebraicNumbers, hQ⟩ := existsIsUnitFactorial_2 y hy b N tb dbImpl
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have A1 : 1 ≤ A := by linarith
      have p2 : 2 ≤ A + finrank ℚ k := by linarith
      by_cases smImpl : H.MatrixDerivationCondition D x ((A ^ e) ^ c₁)
      · obtain ⟨U, N', ne, nInProof_4, hUBound, logDetGt, hN'⟩ := smImpl
        obtain ⟨s1, s2, s3Impl, s4Impl⟩ := polynomialIdentity_2 addBound_3 dimInProof_2 oneLtLog tb lb w p nInProof_4 hUBound ne dbImpl logDetGt
        refine (ih A A2 y hy y' k₀ k i₀ kkImpl i' _ _ s1 s2 s4Impl ?_ (by have := Submodule.finrank_lt_finrank_of_lt s3Impl; omega)).imp
          (fun ⟨V, M, a1, a2, a3, a4Impl, ackBound_2⟩ => ⟨V, M, a1, a2, a3, a4Impl.trans (pow_le_pow_right₀ A1 (by omega)), ackBound_2⟩)
          fun h => prodLeProdPowLePowLeftLe h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (by linarith) (by omega)))
        rw [Nat.cast_mul, pow_add, pow_mul]
        exact mul_le_mul hN hN' (Nat.cast_nonneg _) (by positivity)
      have hToOverEqSpecIdentity : ∀ z : ℝ, 2 ≤ z → (W : ℝ) ≤ z ^ W := fun z h =>
        le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h W)
      refine (la y y' x k₀ k b Q A (A ^ e) ((A ^ e) ^ c₁) (A ^ q) i₀ kkImpl i' (((dimInProof_2 D b y).2 tb).1 x w)
        (TorCondition.matrixIdentity_28 w.2 ▸ TorCondition.yMemSubmoduleSubmodule tb.1.1) hQ (fun x' E _ ξ h h' => (idealMembership _ (A2.trans (le_self_pow₀ A1 (by omega))) x x' E ξ h h').resolve_left smImpl)
        A1 (by positivity) (by positivity) ?_ ?_).imp
          (fun h => ⟨b, N, tb, lb, dbImpl, hN.trans (pow_le_pow_right₀ A1 (by omega)), TorCondition.matrixIdentity_28 w.2 ▸ h⟩)
          fun h => prodLeProdPowLePowLeftLe h (fun _ => id) (add_le_add le_rfl (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))))
      · exact hq ▸ addLePow_3 A2 (le_trans (by exact_mod_cast countableAlgebraicNumbers) (powBoundInProof_68 (by positivity)
          (addLePow_3 A2 hN (A2.trans_eq (pow_one A).symm)) κ)) (pow_zero A).ge
      · rw [he, pow_succ A, pow_add, pow_mul]
        have := hToOverEqSpecIdentity A A2
        gcongr
      · have l : A ≤ A + finrank ℚ k := by linarith
        rw [pow_add, pow_add, pow_mul]
        exact mul_le_mul (mul_le_mul (hToOverEqSpecIdentity _ p2) (by gcongr) (by positivity) (by positivity)) (addLePow_3 p2
          (pow_le_pow_left₀ d0 (by linarith) 2) (powBoundInProof_68 (by positivity) (pow_le_pow_left₀ (by linarith) l e) c₁))
          (by positivity) (by positivity)
  obtain ⟨c, key⟩ := key (finrank ℚ (MatrixMvPolynomialCondition D.n ℚ) + 1) 0
  refine ⟨c, fun A A2 y y' k₀ k _ _ i₀ kkImpl i' => ?_⟩
  obtain ⟨γ, hγ, r⟩ := hR y i₀.1
  have i₁ := (univPiFinset D _ k₀ y i₀).1 γ hγ
  have := key A A2 _ r y' k₀ k i₁ kkImpl i' ⊥ 1 ⟨TorCondition.submoduleMemBot i₁.1, fun _ _ _ => bot_le⟩ bot_le
    ⟨one_pos, fun a => ⟨0, funext fun _ => Int.cast_zero, fun x (h : x = 0) => by rw [h, mulVec_zero, dotProduct_zero]⟩⟩
    (by simp) (by omega)
  rw [(rangeIff_3 i₀.1 i₁.1).2 ⟨γ, hγ, _, rfl, rfl⟩] at this
  refine this.imp_left fun h => ?_
  have := cardBound_62 lv mulVecLinArithmeticAction (inv_mem hγ) h
  rwa [← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval] at this

theorem hcoordEachAddBound (a : SubmoduleFrameSubalgebraEmbGraphData) : NumberFieldLamCondition_2 := logLam a.G.f.coeffX_5
theorem addBound_54 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (f1 : ThetaFunctions.hcoordEach) : SubgroupZModModelCondition_7 := matrixDetMatrix a.wt a.h0 f1 x.lv x.addBound_3 x.dimInProof_2 x.mulVecLinArithmeticAction y.oneLtLog
end MixedShimura.PosSubmoduleEquivTendstoLocallyData
