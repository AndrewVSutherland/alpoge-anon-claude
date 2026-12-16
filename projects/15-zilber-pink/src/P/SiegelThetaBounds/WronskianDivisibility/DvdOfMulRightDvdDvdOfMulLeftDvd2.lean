import P.SiegelThetaBounds.WronskianDivisibility.IsHomogeneousIsDomain
import P.PureShimuraBounds.ZariskiClosureBounds.AckAckMonoRight
import P.SiegelThetaBounds.WronskianDivisibility.DvdOfMulRightDvdDvdOfMulLeftDvd

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.submoduleInProof_11.ExistsConsOfLengthEqAddOneLeSuccTheory
open ValInvImpTheory
def addSubgroupInProof_6 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
variable {c c' : ℕ} {f g : ℕ → ℕ}
theorem addSubgroupInProof_6.const (n : ℕ) : addSubgroupInProof_6 n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem addSubgroupInProof_6.idImpl : addSubgroupInProof_6 1 fun X => X := fun _ _ => (pow_one _).ge
theorem addSubgroupInProof_6.mul (h : addSubgroupInProof_6 c f) (h' : addSubgroupInProof_6 c' g) : addSubgroupInProof_6 (c + c') fun X => f X * g X := fun X l =>
  (Nat.mul_le_mul (h X l) (h' X l)).trans_eq (pow_add ..).symm
theorem addSubgroupInProof_6.add (h : addSubgroupInProof_6 c f) (h' : addSubgroupInProof_6 c' g) : addSubgroupInProof_6 (c + c' + 1) fun X => f X + g X := fun X l => by
  have u := (h X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c'))
  have v := (h' X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left c' c))
  rw [pow_succ]; nlinarith
theorem addSubgroupInProof_6.pow (h : addSubgroupInProof_6 c f) (n : ℕ) : addSubgroupInProof_6 (c * n) fun X => f X ^ n := fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (h X l) n
variable {R a n r N e : ℕ} (factorialBoundIdentity : ContainsSpecialLinearImpl R)
include factorialBoundIdentity
theorem ackBound (ha : a ≤ A 9 R) (hn : n ≤ R) (hr : r ≤ R) (hN : N ≤ R) (he : e ≤ A 9 R) : ∃ c ≤ A 40 R, addSubgroupInProof_6 c fun M =>
    (a * (n + 2).factorial + M) * (((M + 2 + 1) * n + 1) * (4 * r + 1) * (M + 1) ^ N + 1) * (((M + 2 + 1) * n + e + 9) * (2 * M) + 1) := by
  constructor; constructor; swap
  · repeat' with_reducible first | exact addSubgroupInProof_6.const _ | exact addSubgroupInProof_6.idImpl | apply addSubgroupInProof_6.add | apply addSubgroupInProof_6.mul | apply addSubgroupInProof_6.pow
  repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ad factorialBoundIdentity | apply evalGtIdentity factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity | apply traceEqZero factorialBoundIdentity
theorem submoduleEqJ (ha : a ≤ R) (hn : n ≤ R) : (a * (R + 1) ^ n) ^ (1 + (2 * R + 1) * n + 1 + 1) ≤ A 9 R ∧ 1 + (2 * R + 1) * n + 1 + 1 + 1 ≤ A 9 R := by
  have : R ≤ R := le_rfl
  constructor <;> repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ad factorialBoundIdentity | apply evalGtIdentity factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity | apply traceEqZero factorialBoundIdentity
end PureShimuraBounds.submoduleInProof_11.ExistsConsOfLengthEqAddOneLeSuccTheory

namespace PureShimura.HeckeWronskians.DvdOfMulRightDvdExistsConsOfLengthTheory
open Matrix PureShimura.N PureShimura.N.LeOrderSmulMonomialOneEqTheory SiegelModularVarieties.IntegralClosureBounds
open Finsupp (degree single)
section
variable {k : IntermediateField ℚ ℂ} {D d e m r δ : ℕ} {A ι : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} {R : elimCard A N} {G : ι → A}
theorem submoduleMembership_15 (h : ∀ i, submoduleInProof_3 k R δ m (D ^ e) (G i)) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (s : Finset ι) :
    submoduleInProof_3 k R δ m (D ^ ((e + 1) * s.card)) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact singleEqInr
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm (G _)]; exact ih.mul (h i) h0 h1 h2
theorem submoduleCard_20 [Fintype ι] {P : MvPolynomial ι ℂ} (p : P.totalDegree ≤ r) (q : ∀ ν, mvPowerSeries_3 k d (P.coeff ν))
    (a : d * (r + 1) ^ Fintype.card ι ∣ D) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (h : ∀ i, submoduleInProof_3 k R δ m D (G i)) :
    submoduleInProof_3 k R δ m (D ^ (1 + (2 * r + 1) * Fintype.card ι + 1 + 1)) (MvPolynomial.aeval G P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', pow_succ]
  refine inlIdentity_9 (fun ν hν => submoduleInProof_3.mul (submoduleNatDegree ((q ν).up ((dvd_of_mul_right_dvd a).trans (by simp)) (by positivity)))
    (submoduleMembership_15 (fun i => ?_) h0 h1 h2 _) h0 h1 h2) ((PureShimuraBounds.primePadicAlgCl_2.supportLeCard_3 p).trans (Nat.le_of_dvd h0 (dvd_of_mul_left_dvd a)))
  exact (submoduleInProof_3.pow (e := 1) ((pow_one D).symm ▸ h i) h0 h1 h2 _).le h0 h1 (Nat.mul_le_mul_left 2 (PureShimuraBounds.primePadicAlgCl_2.degBoundInProof p hν i))
end

theorem submoduleInProof_373 : PureShimuraBounds.submoduleInProof_11.MatrixConditionMvPolynomialCondition := by
  intro A _ _ N R ι _ n G b b' P Q l Λ k submoduleInProof_30 d factorialBoundIdentity mulLeCast cd d0 inrGt dg h1 h2 h3 h4 h5 h6Impl h7 h8Impl
  haveI := mulLeCast.1
  obtain ⟨J, hJImpl⟩ : ∃ J : ι → Fin n → ℂ, ∀ t r, R.ev (MvPolynomial.aeval G (Q t r)) = J t r := ⟨_, fun _ _ => rfl⟩
  obtain ⟨D₀, e, s0, z1Impl, z2Impl, s1, s2, s3Impl⟩ : ∃ D₀ e, 0 < D₀ ∧ D₀ ≤ PureShimuraBounds.A 9 submoduleInProof_30 ∧ e + 1 ≤ PureShimuraBounds.A 9 submoduleInProof_30 ∧ d ∣ D₀ ∧ (∀ t r, mvPowerSeries_3 k D₀ (J t r)) ∧
      ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 0 < D → 0 < δ → (∀ t, submoduleInProof_3 k R δ m D (G t)) → 0 < e ∧
        submoduleInProof_3 k R δ m (D ^ e) (MvPolynomial.aeval G P) ∧ ∀ t r, submoduleInProof_3 k R δ m (D ^ e) (MvPolynomial.aeval G (Q t r)) := by
    have u := PureShimuraBounds.submoduleInProof_11.ExistsConsOfLengthEqAddOneLeSuccTheory.submoduleEqJ factorialBoundIdentity inrGt (show Fintype.card ι ≤ submoduleInProof_30 by omega)
    have v := dvd_pow_self (d * (submoduleInProof_30 + 1) ^ Fintype.card ι) (Nat.succ_ne_zero (1 + (2 * submoduleInProof_30 + 1) * Fintype.card ι + 1))
    refine ⟨_, _, by positivity, u.1, u.2, dvd_of_mul_right_dvd v, fun t r => ?_, fun D δ m a1 a2 a3 a4Impl ackBound_2 => ⟨Nat.succ_pos _,
      submoduleCard_20 dg.1 (fun ν => (h1 ν).1) (v.trans a1) a3 a4Impl a2 ackBound_2, fun t r =>
        submoduleCard_20 (dg.2 t r) (fun ν => (h1 ν).2 t r) (v.trans a1) a3 a4Impl a2 ackBound_2⟩⟩
    rw [← hJImpl]
    exact addLeN.1 (submoduleCard_20 (m := 0) (dg.2 t r) (fun ν => (h1 ν).2 t r) dvd_rfl (by positivity) one_pos (one_dvd _) fun i =>
      addLeN.2 fun w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ mvPowerSeries_3.up (h4 i) (dvd_mul_right _ _) (by positivity)) [] le_rfl
  have s4Impl : mvPowerSeries_3 k D₀ l := mvPowerSeries_3.up h2 s1 s0
  have cardGt : ∀ a, mvPowerSeries_3 k D₀ (Λ a) := fun a => mvPowerSeries_3.up (h3 a).1 s1 s0
  have synthInstanceCheckSynthOrder : ∀ a r, mvPowerSeries_3 k D₀ (R.supportMemIdeal [a] (G (b r))) := fun a r => mvPowerSeries_3.up ((h3 a).2 r) s1 s0
  have valuationSubringMembership : ∀ t, mvPowerSeries_3 k D₀ (R.ev (G t)) := fun t => mvPowerSeries_3.up (h4 t) s1 s0
  obtain ⟨F, f1, f2⟩ : ∃ F : Option (ι × Fin n) → A, (∀ o, R.ev (F o) = 0 ∧ ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 2 ≤ D → 0 < δ →
      (∀ t, submoduleInProof_3 k R δ m D (G t)) → submoduleInProof_3 k R δ m (D ^ (e + 1)) (F o)) ∧ ∀ a t, R.d a (G t) = ∑ r, J t r • R.d a (G (b r)) +
        ∑ o : Option (Fin n), F (o.map (t, ·)) * R.d a (G (o.elim t b)) := by
    refine ⟨fun o => o.elim (1 - MvPolynomial.aeval G P) fun p => MvPolynomial.aeval G (Q p.1 p.2) - algebraMap ℂ A (J p.1 p.2),
      Option.rec ⟨by simp only [Option.elim, map_sub, map_one, h5, sub_self], fun D δ m a1 a2 a3 a4Impl ackBound_2 => ?x⟩
        fun p => ⟨(map_sub _ _ _).trans (sub_eq_zero.2 ((hJImpl _ _).trans (R.ev.commutes _).symm)), fun D δ m a1 a2 a3 a4Impl ackBound_2 => ?y⟩, fun a t => ?_⟩
    case x =>
      simp only [Option.elim, sub_eq_add_neg]
      exact (singleEqInr.le (by omega) a4Impl e.zero_le).add (s3Impl D δ m a1 a2 (by omega) a4Impl ackBound_2).2.1.existsCharZeroIsAlgClosed a3
    case y =>
      have u := s3Impl D δ m a1 a2 (by omega) a4Impl ackBound_2
      simp only [Option.elim, sub_eq_add_neg]
      exact (u.2.2 _ _).add (submoduleNatDegree ((s2 _ _).up (a1.trans (dvd_pow_self D u.1.ne')) (by positivity))).existsCharZeroIsAlgClosed a3
    simp only [Fintype.sum_option, Option.map, Option.elim, sub_mul, Finset.sum_sub_distrib, ← h6Impl, Algebra.smul_def]
    ring
  generalize e + 1 = e' at z2Impl f1
  obtain ⟨c, c1, hc⟩ := PureShimuraBounds.submoduleInProof_11.ExistsConsOfLengthEqAddOneLeSuccTheory.ackBound factorialBoundIdentity z1Impl (show n ≤ submoduleInProof_30 by omega) mulLeCast.2.1 (show N ≤ submoduleInProof_30 by omega) z2Impl
  refine ⟨c, c1, fun M₀ => ?_⟩
  have m1 : M₀ ≤ M₀ + 2 ∧ 2 ≤ M₀ + 2 := by omega
  generalize M₀ + 2 = M at m1
  have n1 : ∀ D, D₀ ∣ D → 2 ≤ D → ∀ ν ∈ powBoundCastInjective N M, ∀ r s, mvPowerSeries_3 k (D ^ (M + 2))
      (((l * optionEquivLeftEqZero Λ ν) • (1 : FlipCondition n ℂ) - of fun r s => J (b' r) s) r s) := fun D a1 a2 ν hν r s => by
    rw [Matrix.sub_apply, sub_eq_add_neg, Matrix.smul_apply, Matrix.one_apply]
    refine mvPowerSeries_3.add (D := D ^ (M + 1)) ?_ ((s2 _ _).existsCharZeroIsAlgClosed.up (a1.trans (dvd_pow_self D M.succ_ne_zero)) (by positivity)) a2
    split_ifs
    · rw [smul_eq_mul, mul_one, mul_comm]
      exact ((degreeInProof_2 (fun a => (cardGt a).up a1 (by omega)) ν).le (by omega) (degreeIff.1 hν)).mul (s4Impl.up a1 (by omega))
    · rw [smul_zero]
      exact zeroLePosOfMulPosLeft
  have n2Impl : ∀ D, D₀ * (n + 2).factorial * 2 ^ M ∣ D → 0 < D →
      D₀ ∣ D ∧ 2 ^ M ∣ D ∧ n + 2 ≤ D ∧ n.factorial ≤ D := fun D a1 a2 =>
    have a3 := dvd_of_mul_right_dvd a1
    have a4Impl := Nat.le_of_dvd a2 (dvd_of_mul_left_dvd a3)
    ⟨dvd_of_mul_right_dvd a3, dvd_of_mul_left_dvd a1,
      (Nat.self_le_factorial _).trans a4Impl, (Nat.factorial_le le_self_add).trans a4Impl⟩
  have toNNRealSubmodule := n2Impl _ dvd_rfl (by positivity)
  obtain ⟨D, e1, e2, e3Impl, e4⟩ := finrankStrictBound_7 (powBoundCastInjective N M) (by positivity) (fun ν hν => detInProof_4 toNNRealSubmodule.2.2.2
    (n1 _ toNNRealSubmodule.1 (le_add_self.trans toNNRealSubmodule.2.2.1) ν hν)) cardEqNcard
  obtain ⟨g1, continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ := n2Impl D e1 e2
  have powBoundInProof_3 : ∀ ν ∈ powBoundCastInjective N M, ∀ r s, mvPowerSeries_3 k (D ^ ((M + 2 + 1) * n + 1 + 1))
      (((l * optionEquivLeftEqZero Λ ν) • (1 : FlipCondition n ℂ) - of fun r s => J (b' r) s)⁻¹ r s) := fun ν hν r s => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, mul_comm (_⁻¹ : ℂ), adjugate_apply]
    refine (detInProof_4 decayLog fun i j => ?_).mul (e4 ν hν)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [posOfMulPosLeftPowDvdPow (by positivity), zeroLePosOfMulPosLeft, n1 D g1 (by omega) ν hν i j]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = D ^ ((M + 2 + 1) * n + e' + 9) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have main : ∀ m ≤ M, ∀ t, submoduleInProof_3 k R δ m D (G t) := fun m => by
    induction m with
    | zero => exact fun _ t w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ (valuationSubringMembership t).up (g1.mul_right _) (by positivity)
    | succ m ih =>
    intro hm t w hw
    replace ih := ih (by omega)
    obtain hw | hw := (Nat.le_succ_iff.1 hw)
    · exact ih t w hw
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    obtain rfl : w.length = m := Nat.succ_injective hw
    have liftExistsNatGe := (pow_dvd_pow 2 (Nat.le_of_succ_le hm)).trans continuousLinearMapInProof
    have y1Impl : ∀ t, mvPowerSeries_3 k (δ ^ (2 * w.length) * D ^ (e' + 3)) (R.supportMemIdeal (a :: w) (G t) - ∑ r, J t r * R.supportMemIdeal (a :: w) (G (b r))) := fun t => by
      rw [elimCard.supportMemIdeal, f2, (matrixIdentity_159 R w).map_add, sumIdentity_150, sumIdentity_150]
      simp only [(matrixIdentity_159 R w).map_smul, smul_eq_mul, elimCard.supportMemIdeal]
      rw [add_sub_cancel_left, pow_succ, ← mul_assoc]
      refine sumMembership_10 (fun o _ => (coeffIdentity_21 (E := δ ^ (2 * w.length) * D ^ (e' + 1)) w fun u v c => ?_).up
        (by rw [pow_succ D (e' + 1), ← mul_assoc]; exact mul_dvd_mul_left _ liftExistsNatGe) (by positivity)) (by simp; omega)
      cases u with
      | nil => rw [elimCard.supportMemIdeal, (f1 _).1, zero_mul]; exact zeroLePosOfMulPosLeft
      | cons a' u =>
        rw [List.length_cons] at c
        refine (((f1 _).2 D δ _ g1 liftExistsNatGe (by omega) δ0 ih (a' :: u) (by simp; omega)).mul
          (ih _ (a :: v) (by simp; omega))).up (dvd_of_eq ?_) (by positivity)
        rw [mul_mul_mul_comm, ← pow_add δ, mul_comm, List.length_cons, List.length_cons]
        exact congrArg (δ ^ · * _) (by omega)
    have y2 : ∀ r, mvPowerSeries_3 k (δ ^ (2 * w.length) * D ^ ((M + 2 + 1) * n + 1 + 1 + (e' + 3) + 1)) (R.supportMemIdeal (a :: w) (G (b r))) := fun r => by
      cases w with
      | nil => exact (synthInstanceCheckSynthOrder a r).up ((g1.trans (dvd_pow_self D (Nat.succ_ne_zero _))).mul_left _) (by positivity)
      | cons a' w =>
        obtain ⟨ν, v1, v2⟩ := matrixNeNatAbs Λ (a :: a' :: w)
        have v3 := h8Impl (a :: a' :: w) (by simp)
        simp only [hJImpl, v2] at v3
        refine (congrArg _ (sumIdentity_317 v3 (x := fun r => R.supportMemIdeal (a :: a' :: w) (G (b r))) ?_ r)).mp
          (powSuccPowAdd (powBoundInProof_3 ν (degreeIff.2 (v1.trans_le hm)) r) (fun s => y1Impl (b' s)) (by simp; omega))
        rw [sub_mulVec, smul_mulVec, one_mulVec]
        funext s
        rw [h7, v2]
        rfl
    rw [← sub_add_cancel (R.supportMemIdeal (a :: w) (G t)) (∑ r, J t r * R.supportMemIdeal (a :: w) (G (b r)))]
    refine (((y1Impl t).up (mul_dvd_mul_left _ (pow_dvd_pow D (by omega))) (by positivity)).add (powSuccPowAdd (e := 1) (fun r =>
      (s2 t r).up (g1.trans (by simp)) (by positivity)) y2 (by simp; omega)) (le_add_self.trans subgroupInProof_2)).up ⟨D, ?_⟩ (by positivity)
    rw [show 2 * (a :: w).length - 1 = 2 * w.length + 1 from rfl, pow_succ δ]
    generalize δ ^ (2 * w.length) = z
    rw [hδ]
    ring
  refine recCard (D := δ ^ (2 * M) * D) (by positivity) ?_ fun z ⟨t, w, hw, e⟩ => e ▸ (main M le_rfl t w (hw.trans m1.1)).up
    (mul_comm D _ ▸ mul_dvd_mul_left D (pow_dvd_pow δ (by omega))) (by positivity)
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos (hc M m1.2))
  rw [hδ, ← pow_mul, ← pow_succ, pow_mul 2, pow_mul 2, pow_add 2]
  exact Nat.pow_le_pow_left (e3Impl.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _)) _
end PureShimura.HeckeWronskians.DvdOfMulRightDvdExistsConsOfLengthTheory
