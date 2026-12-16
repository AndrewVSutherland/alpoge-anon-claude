import P.TranscendenceValuations.CurveOrbitPoints.Nonnegative
import P.TranscendenceValuations.CurveOrbitPoints.ArithmeticActionIdentity
import P.TranscendenceValuations.CurveOrbitPoints.SequenceOfBlowups

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.T
open ProjectiveDynamics.K
open FunctionFieldHeights (AlgebraicClosureCarrier)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (MvPolynomialCarrier K N)}

theorem aevalMemSubmodule_2 : CurveOrbitUltraproduct.AddSubmonoidTotalDegreeCondition_2 := by
  intro δ b derivationInProof_10
  obtain ⟨C₀, h₀⟩ : ∃ C₀, ∀ e ≤ δ ^ 2, 2 * (ProjectiveDynamics.X.submoduleInProof_8 1 e + e) + coeffEqSupport 1 (ProjectiveDynamics.X.submoduleInProof_8 1 e + e) ≤ C₀ :=
    ⟨_, fun e h => Finset.le_sup (f := fun e => 2 * (ProjectiveDynamics.X.submoduleInProof_8 1 e + e) + coeffEqSupport 1 (ProjectiveDynamics.X.submoduleInProof_8 1 e + e))
      (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  have i := PbImpl.idImpl
  have k := PbImpl.const
  have p1 := (i.add (k 1)).pow 2
  obtain ⟨c, hc⟩ := (((k (2 * C₀)).mul i).add (i.mul ((((((k 3).mul (i.mul (k b))).add (k ((b + 1) ^ 3))).add
    (((i.mul (k b)).add p1).mul (k b))).add (k 1)).add ((k b).mul ((((k 3).mul p1).mul (i.add (k 1))).add
      (((k 3).mul p1).pow 2)))))).evalIdentity_12
  clear i k p1
  refine ⟨c + C₀ + δ ^ b + 2, fun n d hn q H j r t algebraMapIdentity_5 rNeEval inv hH normLeC finValuation z => ?_⟩
  have mp := fun i => matrixPos_2 (d.C.C i)
  have D1 : 0 < d.D := (mp 0).trans_le (d.C.le 0 (Nat.zero_le _))
  have naturalInProof_38 : (1 : ℝ) ≤ δ ^ d.J := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
  obtain ⟨hOneBound_28, U1Impl⟩ := d.one
  have H0 : 0 ≤ H := (ValuationHeightToolkit.affineHeightNonneg _).trans hH
  obtain rfl | t0 := eq_or_ne t 0
  · exact valueEqZero_33.trans_le (by positivity)
  have rangeInProof_5 : b ≤ d.J := (Nat.pow_le_pow_iff_right derivationInProof_10).1
    (le_trans (by omega) ((Nat.le_mul_of_pos_right n (Nat.pow_pos D1)).trans d.factorialBound))
  have genIdentity : ∀ i ≤ 3 * d.J, ∀ x, x ≤ n → GeneralPositionImpl (x * d.D) (d.C.X i) := fun i a x y => (d.C.gen i a).1.mono (Nat.mul_le_mul y
    ((Nat.le_mul_of_pos_left _ Module.finrank_pos).trans (Nat.le_self_pow (by omega) _))) subset_rfl
  let s : ℕ → MvPolynomialCarrier AlgebraicClosureCarrier 1 := fun i => i.rec t fun i y => ((d.C.φ (j + i)).map d.σ).arithmeticActionImpl y
  have hs : ∀ i, j + i ≤ 3 * d.J → s i ≠ 0 ∧
      (∃ c : AlgebraicClosureCarrier, (d.C.C (j + i)).mvPolynomialEqAeval (s i) = c • (d.f.up d.σ)^[i] ((d.C.C j).mvPolynomialEqAeval t)) ∧ δ ^ i *
        (d.C.m j * aevalIdentity_28 t - d.D * (C₀ * (d.τ + 1))) ≤ d.C.m (j + i) * aevalIdentity_28 (s i) - d.D * (C₀ * (d.τ + 1)) := fun i => by
    induction i with
    | zero => exact fun _ => ⟨t0, ⟨1, (one_smul _ _).symm⟩, by rw [pow_zero, one_mul]; rfl⟩
    | succ i ih =>
      intro a
      obtain ⟨a1, ⟨c, a2⟩, a3⟩ := ih (by omega)
      obtain ⟨c', a4Impl⟩ := arithmeticActionIdentity_92 d.C (j := j + i) a (s i)
      obtain ⟨b1Impl, b2Impl, b3Impl, -⟩ := d.C.step (j + i) a
      refine ⟨EncPrimrecCondition.arithmeticActionNeZero _ a1, ⟨c' * c ^ δ, a4Impl.trans ?_⟩, ?_⟩
      · rw [a2, Function.iterate_succ_apply', ← smul_smul]
        exact congrArg _ (funext fun l => by
          simp only [MvPolynomialIsHomogeneousAlgebraic.up, ← eval_map, mvPolynomialIdentity_13 ((d.f.hom l).map d.σ), Pi.smul_apply, smul_eq_mul])
      have := h₀ _ b2Impl
      have b4Impl := (aevalIdentityBound_8 (σ := d.σ) (Nat.pos_of_ne_zero fun w => (Nat.mul_pos (show 0 < δ by omega)
        (mp (j + i))).ne' (by rw [← b1Impl, w, zero_mul])) b3Impl
        ((genIdentity _ (by omega) _ (by omega)).mono (Nat.le_mul_of_pos_right _ D1) subset_rfl) (d.low _ (by omega)) (d.low _ a)
        a1).trans (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_of_add_le_right this)) (by positivity)) _)
      have pointSubmoduleLePow := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (d.C.le _ a)) (show 0 ≤ C₀ * (d.τ + 1) by positivity)
      have phiInProof := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ δ by exact_mod_cast derivationInProof_10)
        (show 0 ≤ d.D * (C₀ * (d.τ + 1)) by positivity)
      replace b4Impl := mul_le_mul_of_nonneg_left b4Impl (d.C.m (j + i + 1)).cast_nonneg
      rw [← mul_assoc, ← Nat.cast_mul, mul_comm (d.C.m _), b1Impl, Nat.cast_mul] at b4Impl
      rw [pow_succ', mul_assoc]
      refine (mul_le_mul_of_nonneg_left a3 δ.cast_nonneg).trans ?_
      change _ ≤ d.C.m (j + i + 1) * aevalIdentity_28 (EncPrimrecCondition.arithmeticActionImpl _ _) - _
      change (d.C.m (j + i + 1) : ℝ) * _ ≤ _ at pointSubmoduleLePow
      linarith
  have u := algebraMapIdentity_5.2.aeval _ (EncPrimrecCondition.natDegreeNeEval d.g).hom
  have u0 := (EncPrimrecCondition.natDegreeNeEval d.g).bindNeZero one_pos algebraMapIdentity_5.1
  obtain ⟨i, hi⟩ : ∃ i : Fin (b + 1), ¬ map d.σ (d.C.C (j + (d.J + i))).q ∣ bind₁ (EncPrimrecCondition.natDegreeNeEval d.g).F q := by
    by_contra! w
    have := (totalDegree_le_of_dvd_of_isDomain (Fintype.prod_dvd_of_isRelPrime (fun i l e =>
      (d.C.C _).prime.irreducible.isRelPrime_iff_not_dvd.2 fun x => e (Fin.ext (by
        have := d.C.ne _ (by omega) _ (by omega) (isUnitIffEqCOfIsReducedIsUnitDvd _ _ ((d.C.C _).prime.associated_of_dvd (d.C.C _).prime x))
        omega))) w) u0).trans u.totalDegree_le
    rw [(IsHomogeneous.prod _ _ _ fun i _ => (d.C.C _).hom.2.map d.σ).totalDegree
      (Finset.prod_ne_zero_iff.2 fun i _ => (d.C.C _).prime.ne_zero)] at this
    have := (Finset.card_nsmul_le_sum _ _ 1 fun i _ => mp _).trans this
    simp at this
    omega
  have lv : j + (d.J + i) ≤ 3 * d.J := by omega
  have explicitBounds_10 := d.C.le _ lv
  obtain ⟨-, ⟨c', a2⟩, a3⟩ := hs _ lv
  obtain ⟨y, ρ, ackBound_4, e, hy⟩ := evalDistinct_19 (d.C.C (j + (d.J + i))) ((genIdentity _ lv 2 (by omega)).mono (by omega) subset_rfl)
    (d.low _ lv) d.g (by positivity) fun x a => d.flat _ (by
      obtain ⟨k, l, c, kl, w⟩ := ((d.C.gen _ lv).2 x a).2
      have sc := fun n => Function.Semiconj.iterate_right (f := (d.σ ∘ ·)) (ga := d.f.arithmeticActionImpl) (gb := d.f.up d.σ)
        (fun x => funext fun i => eval₂_comp _ _ _) n fun l => eval x ((d.C.C (j + (d.J + i))).ι l)
      refine ⟨k, l, d.σ c, kl, ?_⟩
      rw [show (d.C.C _).mvPolynomialEqAeval (d.σ ∘ x) = d.σ ∘ _ from funext fun l => (eval₂_comp _ _ _).symm, ← sc, ← sc, w]
      exact funext fun _ => map_mul d.σ _ _)
  have ev : ∀ x, eval x (bind₁ (powIffCast y) q) = ρ ^ q.totalDegree * eval (d.g.1 *ᵥ (d.C.C _).mvPolynomialEqAeval x) q := fun x => by
    rw [evalIdentity_8, e, mvPolynomialIdentity_13 algebraMapIdentity_5.2]
  have a4Impl := aevalIdentityBound_6 algebraMapIdentity_5.2 y (fun w => hi (aDivisibility_3 _ u (MvPolynomial.funext fun x => by
    rw [evalIdentity_135, EncPrimrecCondition.evalIdentity_56, EncPrimrecCondition.arithmeticActionIdentity_33, map_zero]
    exact (mul_eq_zero.1 ((ev x).symm.trans (by rw [w, map_zero]))).resolve_left (pow_ne_zero _ ackBound_4)))) (t := s (d.J + i)) (by
    rw [ev, a2, mulVec_smul, mvPolynomialIdentity_13 algebraMapIdentity_5.2, Nat.le_induction (P := fun l _ => eval (d.g.1 *ᵥ (d.f.up d.σ)^[l]
      ((d.C.C j).mvPolynomialEqAeval t)) q = 0) z (fun l _ h => Function.iterate_succ_apply' _ _ _ ▸ inv _ h) _ (by omega), mul_zero,
      mul_zero])
  have ackBound_2 : aevalIdentity_28 (s (d.J + i)) ≤ rtImpl b d.D + (H + b * (3 * (d.D + 1) ^ 2 * (d.U + d.D * d.τ) + (3 * (d.D + 1) ^ 2) ^ 2)) :=
    a4Impl.trans (add_le_add (Nat.cast_le.2 (by unfold rtImpl; gcongr)) (add_le_add hH (mul_le_mul (Nat.cast_le.2 rNeEval)
      (hy.trans (by gcongr)) (ProjectiveDynamics.X.aevalIdentityNonneg_3 _) b.cast_nonneg)))
  replace hc : (2 * C₀ * d.D + d.D * (rtImpl b d.D + 1 + b * (3 * (d.D + 1) ^ 2 * (d.D + 1) + (3 * (d.D + 1) ^ 2) ^ 2)) : ℝ) ≤
      (c + C₀ + δ ^ b + 2 : ℕ) * d.D ^ (c + C₀ + δ ^ b + 2) := by
    exact_mod_cast (hc _ D1).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right D1 (by omega)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  have powerSeries : 0 ≤ (d.U + H) / δ ^ d.J := by positivity
  have T1 : d.τ + (d.U + H) ≤ δ ^ (d.J + i) * (d.τ + (d.U + H) / δ ^ d.J) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.2 (by omega))
      (Nat.le_add_right d.J i)) (by positivity))
    rw [mul_add, mul_div_cancel₀ _ (by positivity)]
    exact add_le_add_left (le_mul_of_one_le_left (by positivity) naturalInProof_38) _
  generalize (d.U + H) / δ ^ d.J = W at *
  have ackBound_3 : aevalIdentity_28 (s (d.J + i)) ≤ (rtImpl b d.D + 1 + b * (3 * (d.D + 1) ^ 2 * (d.D + 1) + (3 * (d.D + 1) ^ 2) ^ 2)) *
      (d.τ + (d.U + H)) := by
    rw [add_mul, add_mul, add_assoc, mul_assoc, add_mul, mul_assoc _ _ (_ + _), add_comm (d.D : ℝ) 1, add_mul 1]
    rw [add_comm (d.D : ℝ) 1] at ackBound_2
    refine ackBound_2.trans (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) ?_)
    gcongr
    exacts [by linarith, by linarith, by linarith, le_mul_of_one_le_right (by positivity) (by linarith)]
  have a7 := le_of_mul_le_mul_left ((a3.trans (sub_le_self _ (by positivity))).trans ((mul_le_mul (Nat.cast_le.2 explicitBounds_10)
    (ackBound_3.trans (mul_le_mul_of_nonneg_left T1 (by positivity))) (ProjectiveDynamics.X.aevalIdentityNonneg_3 _) (Nat.cast_nonneg _)).trans_eq (by
      rw [← mul_assoc, mul_left_comm]))) (by positivity)
  have ackBound_5 : aevalIdentity_28 t ≤ d.C.m j * aevalIdentity_28 t := le_mul_of_one_le_left (ProjectiveDynamics.X.aevalIdentityNonneg_3 _) (Nat.one_le_cast.2 (mp j))
  change aevalIdentity_28 t ≤ _
  nlinarith [mul_nonneg (mul_nonneg d.D.cast_nonneg C₀.cast_nonneg) (show 0 ≤ d.τ - 1 + 2 * W by linarith)]
theorem ofFnEqX : CurveOrbitUltraproduct.AevalConditionCondition_6 := fun _ => aevalMemSubmodule_2

end ProjectiveDynamics.T
