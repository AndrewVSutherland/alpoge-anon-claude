import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg

set_option autoImplicit false
noncomputable section
namespace UniformPoints.AddOneMulCardSetTheory.C
open IntermediateField Set Submodule UniformPoints.C
open UniformBounds (Box)
open Fintype (card)

theorem ackBound {n d m B t : ℕ} (constantZeroImpl : 0 < B) (t0 : 0 < t) (h : d ≤ n) (h' : m ≤ (d + 3) * B) : 2 * (1 + (n + 1) * (2 * (t + (2 * t + 1) * m * d + 1) + 1)) ≤ 32 * (n + 3) ^ 3 * B * t := by
  obtain ⟨X, hX⟩ : ∃ X, X = (n + 3) * B * (n + 3) * t := ⟨_, rfl⟩
  have a : t ≤ X := hX ▸ Nat.le_mul_of_pos_left t (by positivity)
  have b : (2 * t + 1) * m * d ≤ 3 * X := (Nat.mul_le_mul (Nat.mul_le_mul (show 2 * t + 1 ≤ 3 * t by omega) (h'.trans (Nat.mul_le_mul_right B (Nat.add_le_add_right h 3))))
    (show d ≤ n + 3 by omega)).trans_eq (by rw [hX]; ring)
  have c : (n + 1) * (2 * (t + (2 * t + 1) * m * d + 1) + 1) ≤ (n + 3) * (11 * X) := Nat.mul_le_mul (by omega) (by omega)
  have e : 0 < (n + 3) * X := Nat.mul_pos (by omega) (by omega)
  rw [show 32 * (n + 3) ^ 3 * B * t = 32 * ((n + 3) * X) by rw [hX]; ring]
  rw [show (n + 3) * (11 * X) = 11 * ((n + 3) * X) by ring] at c
  omega

theorem ackMembership (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (elimEqMonomial : UniformBounds.IntermediateFieldInrInlCondition) (integralIdentity : UniformPoints.C.ValuationSubringContainsSpecial) (uniformPoints_55 : UniformPoints.C.LamBoxCondition) (fib : UniformPoints.C.IdealMvPolynomialCondition_3) (valuationBound_15 : UniformPoints.C.ValuationSubringMvPolynomial_2) (existsFiniteDimensionalFinrank : UniformPoints.C.IsAlgClosedCharZeroCondition_8) : UniformPoints.C.SubringPullCondition_2 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E subringInProof_8 ty submoduleZMod _ μ l F _ _ _ _ algebraMapIdentity_5 matrixValuationSubring m0 singleMembership lw d B t w N equivFinInProof aevalLeMul totalDegreeIffEval constantZeroImpl hp finsuppStrictBound wt powBoundCastInjective
  have mul := fun c c' => ((integralIdentity k K M σ z D y E subringInProof_8 ty submoduleZMod μ l singleMembership lw).1 c c').2
  replace uniformPoints_55 := fun (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] => uniformPoints_55 k K M σ z D y E subringInProof_8 ty submoduleZMod μ l F algebraMapIdentity_5 matrixValuationSubring m0 singleMembership lw
  have mono : ∀ c c', c ≤ c' → submoduleInProof_184 D μ y c ≤ submoduleInProof_184 D μ y c' := fun c c' h => span_mono fun f ⟨a, p, q⟩ => ⟨a, p.trans h, q⟩
  have finrankEqSubmodule : ∀ c j, submoduleInProof_184 D μ y c ^ (j + 1) ≤ submoduleInProof_184 D μ y ((j + 1) * c) := fun c j => by
    induction j with
    | zero => rw [zero_add, pow_one, one_mul]
    | succ j ih =>
      rw [pow_succ, add_one_mul (j + 1)]
      exact (mul_le_mul' ih le_rfl).trans (mul _ _)
  have up : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] (U U' : Submodule k M) N, U ≤ U' → Box k F (U : Set M) N → Box k F (U' : Set M) N :=
    fun F _ _ _ _ U U' N h b => ((elimEqMonomial k F M U N).2 b).2.1 1 one_ne_zero _ fun u m => (one_mul u).symm ▸ h m
  have sc : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] (c c' N N' j : ℕ), 0 < j → N' ≤ j * N → j * c ≤ c' → Box k F (submoduleInProof_184 D μ y c : Set M) N →
      Box k F (submoduleInProof_184 D μ y c' : Set M) N' := fun F _ _ _ _ c c' N N' j j0Impl h h' b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j0Impl.ne'
    exact up F _ _ N' ((finrankEqSubmodule c j).trans (mono _ _ h')) (((elimEqMonomial k F M _ N).2 b).1 _ N' h)
  have t0 : 0 < t := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at wt; omega
  obtain ⟨c1, c2⟩ := uniformPoints_55 F (2 * t) w finsuppStrictBound (sc F w _ N _ (2 * t) (by omega) (by rw [mul_assoc]; omega) le_rfl powBoundCastInjective)
  rcases d with _ | d
  · have : Algebra.IsAlgebraic F M := trdeg_eq_zero_iff.1 (aevalLeMul.trans Nat.cast_zero)
    obtain ⟨m, a, b⟩ := valuationBound_15 k K M σ z D y E subringInProof_8 ty submoduleZMod μ _ m0 (c1 fun a => IntermediateField.mem_bot.1 (equivFinInProof a (this.isAlgebraic a)))
    exact ⟨m, a.trans (le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1)) (ackBound (d := 0) (m := 0) constantZeroImpl t0 totalDegreeIffEval (Nat.zero_le _))), b⟩
  obtain ⟨w₀, q, b, f, m, p0, p1, p2, p3Impl, primrecGtPair⟩ := fib k K M σ z D y E subringInProof_8 ty submoduleZMod μ l F algebraMapIdentity_5 matrixValuationSubring m0 singleMembership lw d B (hp d rfl) totalDegreeIffEval aevalLeMul
  obtain ⟨w', c2⟩ := c2 _ _ b f w₀ m p0 p2 primrecGtPair
  obtain ⟨θ, valueNeZero_6, c2⟩ := c2 ((d + 1) * (w' + 1))
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have fg : UniformBounds.IntermediateFieldCharZeroCondition F M := submoduleZMod.fg.imp fun S h => adjoin_eq_top_of_adjoin_eq_top k h
  obtain ⟨D', mvPolynomialLam, -⟩ := (vEqZero F M fg _ f p3Impl).1
  have b1Impl := existsFiniteDimensionalFinrank F M fg _ f D' mvPolynomialLam (w * (w' + 1)) _ θ valueNeZero_6 (by rwa [Fintype.card_fin, mul_left_comm])
  have b2Impl := sc F w (t * (w' + 1) * w) N (w * (w' + 1)) (t * (w' + 1)) (by positivity) ((Nat.mul_le_mul_right _ wt).trans_eq (mul_right_comm _ _ _)) le_rfl powBoundCastInjective
  have b3Impl := up M _ _ _ (mul _ _) (((elimEqMonomial k F M _ _).2 b2Impl).2.2 M _ b1Impl)
  have e : w' ≤ w * (w' + 1) := (Nat.le_succ w').trans (Nat.le_mul_of_pos_left _ finsuppStrictBound)
  obtain ⟨m', a, c⟩ := valuationBound_15 k K M σ z D y E subringInProof_8 ty submoduleZMod μ _ m0 ((uniformPoints_55 M (2 * (t + (2 * t + 1) * m * (d + 1) + 1)) (w * (w' + 1)) (by positivity)
    (sc M _ _ _ _ 2 two_pos le_rfl ((Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.add_le_add_left e _) _)).trans_eq (by ring)) b3Impl)).1 Function.surjective_id)
  exact ⟨m', a.trans (ackBound constantZeroImpl t0 totalDegreeIffEval p1), c⟩
end UniformPoints.AddOneMulCardSetTheory.C
