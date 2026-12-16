import P.PureShimuraBounds.CanonicalModels.OfRealZeroMulVec
import P.PureShimuraBounds.CanonicalModels.MemOfMemNhdsWithinTendstoAt
import P.PureShimuraBounds.CanonicalModels.CharZeroCharZeroOfInjectiveAlgebra
import P.PureShimuraBounds.CanonicalModels.EvalIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.DetZeroAddEqZeroIffNegEqTheory
open PureShimura Matrix PureShimura.L Function LeOfAddLeLeftIffOfFalseTheory
open W (IsStarProjectionCondition)
open InvariantKernel (isAlgebraicIff mvPowerSeries_2 MatrixZModCondition ModelClosedConditionCondition)
open AutomorphicForms.P (mvPolynomialEqSum normLeC)
section
variable {S j n : ℕ} (b : ContainsSpecialLinearImpl S) {K : Type} [Field K] {x y : K} {H D : Dt}
include b
theorem mulEqDiagonal : AckLeAckLtAckRightTheory.finrankEqSubmodule^[4] (A j S) ≤ A (j + 1) S := (AckLeAckLtAckRightTheory.powBoundUnfold (ValInvImpTheory.factorialBound b)).trans_eq ValInvImpTheory.addEqAck.symm
theorem addMemIsUnitNonsingInvIff (h : IsAlgebraicSubringCondition (A j S) x) (k : IsAlgebraicSubringCondition (A j S) y) : IsAlgebraicSubringCondition (A (j + 1) S) (x * y) := impOfNatLe (AckLeAckLtAckRightTheory.subringCard_2 h k (ValInvImpTheory.coeffEqSupport b (by norm_num))) (mulEqDiagonal b)
theorem linearMapAddApply_3 (h : IsAlgebraicSubringCondition (A j S) x) (k : IsAlgebraicSubringCondition (A j S) y) : IsAlgebraicSubringCondition (A (j + 1) S) (x + y) := impOfNatLe (AckLeAckLtAckRightTheory.subringCard_3 h k (ValInvImpTheory.coeffEqSupport b (by norm_num))) (mulEqDiagonal b)
theorem leSuccSubring (h : IsAlgebraicSubringCondition (A j S) x) (k : IsAlgebraicSubringCondition (A j S) y) : IsAlgebraicSubringCondition (A (j + 2) S) (x - y) := by
  have o : 1 ≤ A j S := ValInvImpTheory.coeffEqSupport b (by norm_num)
  have := linearMapAddApply_3 b (impOfNatLe h (monotoneIterateOfIdLeLtAckRightLe_2 j.le_succ S)) (addMemIsUnitNonsingInvIff b (AckLeAckLtAckRightTheory.subringInProof_14 (c := -1) (by rw [abs_neg, abs_one]; exact_mod_cast o) o) k)
  rwa [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
theorem powPos_6 (l : n ≤ S) {f : Fin n → K} (h : ∀ i, IsAlgebraicSubringCondition (A j S) (f i)) : IsAlgebraicSubringCondition (A (j + 1) S) (∑ i, f i) :=
  impOfNatLe (AckLeAckLtAckRightTheory.sumMembership_3 ((Finset.card_fin n).trans_le (ValInvImpTheory.powIdentity_2 l)) fun i _ => h i) (mulEqDiagonal b)
theorem subalgebraInProof_174 {σ τ : Type} {P : Matrix σ (Fin n) ℚ} {Q : Matrix (Fin n) τ ℚ} (l : n ≤ S) (h : subalgebraInProof_3 (A j S) P) (k : subalgebraInProof_3 (A j S) Q) :
    subalgebraInProof_3 (A (j + 2) S) (P * Q) := fun i t => powPos_6 b l fun a => addMemIsUnitNonsingInvIff b (h i a) (k a t)
theorem analyticAtGt_33 {n' : ℕ} {P : Matrix (Fin n') (Fin n) ℚ} {v : MatrixMvPolynomialCondition n ℝ} (l : n ≤ S) (h : subalgebraInProof_3 S P) (s : ∀ i, IsAlgebraicSubringCondition (A j S) (v i)) (i) :
    IsAlgebraicSubringCondition (A (j + 2) S) ((matrixInProof_4 P *ᵥ v) i) := powPos_6 b l fun a => addMemIsUnitNonsingInvIff b (impOfNatLe (K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 (Rat.castHom ℝ) (h i a)) (rBound_3 j S)) (s a)
theorem subalgebraInProof_78 (s : MatrixDerivationCondition D.L S) : subalgebraInProof_3 (A 3 S) (isKillingDistinct D.L ℚ) := fun i k => by
  have o : 1 ≤ S := le_trans (by norm_num) b
  show IsAlgebraicSubringCondition _ (((D.L.c i * D.L.c k).trace : ℤ) : ℚ)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  exact powPos_6 b s.1 fun a => powPos_6 b s.1 fun t => addMemIsUnitNonsingInvIff (j := 0) b (AckLeAckLtAckRightTheory.subringInProof_14 (s.2 ..) o) (AckLeAckLtAckRightTheory.subringInProof_14 (s.2 ..) o)
theorem rNeEval {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {q : ℚ} (onePointValuationBound : MatrixDerivationCondition H.L S) (sD : MatrixDerivationCondition D.L S) (s : IsStarProjectionCondition H) (h : subalgebraInProof_3 (A 3 S) φ)
    (k : φᵀ * isKillingDistinct D.L ℚ * φ = q • isKillingDistinct H.L ℚ) (q0 : 0 ≤ q) {Z : ℕ} (l : A 8 S ≤ Z) :
    ∃ a : ℕ, (Z.factorial : ℝ) * q = a ∧ a ≤ Z.factorial * Z := by
  obtain ⟨i, t, n⟩ : ∃ i t, isKillingDistinct H.L ℚ i t ≠ 0 := by
    by_contra! z
    have : NeZero H.n := ⟨(FixedLocusForms.Bc.valuationIdentity_7 s).ne'⟩
    exact detNeZero (R := ℚ) H.mem (by rw [show isKillingDistinct H.L ℚ = 0 from Matrix.ext z, det_zero])
  have a := subalgebraInProof_174 b sD.1 (subalgebraInProof_174 b sD.1 (P := φᵀ) (fun i j => h j i) (subalgebraInProof_78 b sD)) (subalgebraInProof_36 h (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) S)) i t
  rw [k, Matrix.smul_apply, smul_eq_mul] at a
  have := addMemIsUnitNonsingInvIff b a (K.OptMemAlgebraicClosureIffTheory.subringFderivIdentity (impOfNatLe (subalgebraInProof_78 b onePointValuationBound i t) (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) S)))
  rw [mul_inv_cancel_right₀ n] at this
  obtain ⟨d, u⟩ := (K.ForAllDataInProof.denIsIntegral _ _ (K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 (Rat.castHom ℂ) this)).2.2.2.2.2.2 q rfl
  obtain ⟨c, hc⟩ := Nat.dvd_factorial q.den_pos (d.trans l)
  refine ⟨c * q.num.natAbs, ?_, Nat.mul_le_mul (Nat.le_of_dvd Z.factorial_pos (Dvd.intro_left _ hc.symm))
    ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le u)).trans l)⟩
  rw [hc, Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.2 q0), mul_comm (q.den : ℝ), mul_assoc]
  exact congrArg _ (by exact_mod_cast q.den_mul_eq_num)
end
variable {F : ℕ → ℕ} {D : Dt} {R : ℕ}
theorem mulEqSubring (h : MatrixSubalgebraCondition_2 F) (s : mvPowerSeries_3 D R) : ∃ m E π ι, commuteInProof (m := m) D E π ι ∧ ∀ j, MatrixDerivationCondition (E j).L (F R) ∧ subalgebraInProof_3 (F R) (π j) ∧ subalgebraInProof_3 (F R) (ι j) := by
  obtain ⟨m, E, π, ι, a, p⟩ := h D R s
  have x := fun j => mvPolynomialIsHomogeneous_2 (a j).2.2.2.2.1 mvPolynomialEqSum
  refine ⟨m, fun j => normLeC (x j), π, ι, ⟨fun j => ⟨fun e => (a j).2.1.1 ?_, (a j).2.1.2⟩, fun j => ⟨(a j).2.2.2.2.1.1, fun y t =>
    (AutomorphicForms.P.connectedComponentInEqCastGtEq (x j)).ge ((a j).2.2.2.2.1.2 y t)⟩, fun j => (a j).2.2.2.2.2.1, fun i j => (a j).2.2.2.2.2.2 i, fun y t =>
      (Finset.sum_congr rfl fun j _ => (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y) (mulIdentity_4 (ι j) (π j)).symm)).trans (p y t),
        fun _ => rfl⟩, fun j => ⟨(a j).1.2.1, (a j).2.2.1, (a j).2.2.2.1⟩⟩
  obtain ⟨g, g', -, -, u, f⟩ := Z.submonoidCondition.mulIdentity_64 (x j)
  rw [← one_mulVec (E j).y₀, ← mul_eq_one_comm.1 u, ← mulVec_mulVec, f.trans e, mulVec_zero]
theorem existsMvPolynomialAeval {M w r Z : ℕ} {η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (h : GaloisActionOnPoints.BsImpl M w η) (l : w ≤ Z) {ι : Type} [Finite ι] (v : ι → MatrixMvPolynomialCondition D.n ℝ)
    (m : ∀ i, v i ∈ D.X) : ∃ g ∈ submoduleInProof_158 D (D.subMembership M) Z.factorial, ∀ i, g (v i) ≠ 0 := by
  obtain ⟨⟨𝒯, a, -⟩, finsuppStrictBound, f, -⟩ := h
  obtain ⟨t, ht⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun i => η (v i)) fun i => a.model.ne _ (m i)
  obtain ⟨e, he⟩ := Nat.dvd_factorial finsuppStrictBound l
  have s : (∑ i, (t fun j => if i = j then 1 else 0) • fun y => η y i) ∈ submoduleInProof_158 D (D.subMembership M) w :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (f i)
  refine ⟨_ ^ e, ⟨pow_mem (S := AutomorphicForms.P.subalgebraInProof_6 D) s.1 e, fun γ c y u => by
    rw [Pi.pow_apply, Pi.pow_apply, s.2 γ c y u, mul_pow, ← pow_mul, he]⟩, fun i => pow_ne_zero e fun z => ht i (Eq.trans ?_ z)⟩
  rw [LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem matrixEvalIdentity_5 (cn : AutomorphicForms.BasisAevalIdentityCondition) (kroneckerMapEqTrace : ModelClosedConditionCondition) (withLpEqStar : FixedLocusForms.SubsemiringDepCoprimeCondition) (g : submoduleCompletion F) : SubringValCondition F := fun de natDegreeEqQ hs D D' α z M R s s' lv sq az p => by
  obtain ⟨m, E, π, ι, c, e⟩ := mulEqSubring de s
  have h : addCasesSym D D' (matrixInProof_4 α) z := ⟨DerivationMvPowerSeriesCondition.evalIdentity_40 p.lie, p.cenImpl.1, p.mem⟩
  have r := succHG g R
  have b : ContainsSpecialLinearImpl (F R) := le_trans s.1 r
  have r1 := rBound_3 9 (F R)
  have r2 : F (A 9 (F R)) ≤ F (F (F R)) := g.mono (g.le _)
  have addBound := (succHG g _).trans r2
  have boundRange := s.2.1.1.trans r
  have y0Impl : ∀ i, IsAlgebraicSubringCondition (A 0 (F R)) (D.y₀ i) := fun i => impOfNatLe (s.2.2 (i, ())) r
  have y1Impl := fun j => analyticAtGt_33 b boundRange (e j).2.1 y0Impl
  have toNNRealInProof : ∀ j, mvPowerSeries_3 (E j) (A 9 (F R)) := fun j => ⟨ValInvImpTheory.factorialBound b, ⟨(e j).1.1.trans r1, fun i k t => ((e j).1.2 i k t).trans (Nat.cast_le.2 r1)⟩,
    fun i => by rw [c.b j]; exact impOfNatLe (y1Impl j i.1) (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) _)⟩
  have subalgebraInProof_272 := fun j => subalgebraInProof_174 (j := 0) b boundRange (subalgebraInProof_36 sq r) (e j).2.2
  choose q matrixInProof_58 using fun j => DerivationMvPowerSeriesCondition.charZeroCharZeroOfInjectiveAlgebra_7 (E j) D' _ (c.s j) (lieSub c p.lie j)
  choose a differentiableOnIdentity al using fun j => rNeEval b (e j).1 (ofNatLeSubsemiringDep s' r).2.1 (c.s j) (subalgebraInProof_36 (subalgebraInProof_272 j) (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) _)) (matrixInProof_58 j) (valueNonneg_12 c h p.lie (matrixInProof_58 j))
    ((monotoneIterateOfIdLeLtAckRightLe_2 (by omega) _).trans addBound)
  choose Γ l1 l2Impl using fun j => natDegreeEqQ (E j) D' _ (fderivEqAdd π ι α z j D.y₀) M _ (toNNRealInProof j) (ofNatLeSubsemiringDep s' (r.trans r1)) (c.s j) (subringInProof_92 lv (r.trans r1))
    (subalgebraInProof_36 (subalgebraInProof_272 j) (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) _)) (fun i => linearMapAddApply_3 b (analyticAtGt_33 b boundRange (subalgebraInProof_36 sq r) (fun t => leSuccSubring b (impOfNatLe (y0Impl t) (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) _))
      (analyticAtGt_33 b (e j).1.1 (e j).2.2 (y1Impl j) t)) i.1) (impOfNatLe (az i) (r.trans (rBound_3 8 _)))) (lieSub c p.lie j) (gam_2 c h j _) (addMembership c h mvPolynomialEqSum _ mvPolynomialEqSum)
  have n' := s'.2.1.1.trans (r.trans (r1.trans addBound))
  have hInlEqBy_3 := boundRange.trans (r1.trans addBound)
  have totalDegreeIffEval := fun j => comapDistinct (S := subgroupInProof (π j)) (fun β i => c.totalDegreeIffEval (fun j => factorialMemSubring (subalgebraInProof_36 (e j).2.1 (r1.trans addBound)))
    (fun j => factorialMemSubring (subalgebraInProof_36 (e j).2.2 (r1.trans addBound))) dvd_rfl i j) (l1 j).2.1.ne'
  have isHomogeneousIdentity : ∀ j, ∃ w r η, w ≤ F (F (F R)) ∧ GaloisActionOnPoints.BsImpl (D := E j) 3 w (r := r) η := fun j =>
    let ⟨w, r, η, _, u, v, _⟩ := hs _ _ (toNNRealInProof j) _ le_rfl 3 1 ⟨three_pos, dvd_rfl, ValInvImpTheory.coeffEqSupport b (by norm_num)⟩ one_pos (ValInvImpTheory.coeffEqSupport b (by norm_num))
    ⟨w, r, η, (le_self_add.trans u).trans r2, v.1⟩
  have o : ∀ {x}, x ≤ A 5 (F (F (F R))) → x ≤ casesZero F R := fun t => toFSubmoduleCompletion g t
  replace b : ContainsSpecialLinearImpl (F (F (F R))) := le_trans b (r1.trans addBound)
  generalize F (F (F R)) = Z at r2 differentiableOnIdentity al n' hInlEqBy_3 totalDegreeIffEval isHomogeneousIdentity o b
  have f1 := ValInvImpTheory.traceEqZero b (j := 0) (le_refl Z)
  have u : ∀ {x i j}, x ≤ A i Z → i ≤ j → x ≤ A j Z := fun t l => t.trans (monotoneIterateOfIdLeLtAckRightLe_2 l Z)
  refine ⟨(⨅ j, isPullbackSpec (subgroupInProof (π j)) (D.subMembership (3 * (Z.factorial * Z.factorial))) (Γ j)) ⊓ D.subMembership (3 * (Z.factorial * Z.factorial)),
    Z.factorial * Z.factorial * Z.factorial, Z.factorial * Z * Z.factorial * Z.factorial, memPtsCastLe (maxIdentitySubgroup (Y := Z ^ m) inf_le_right ?_
      (by positivity) (dvd_mul_right _ _)) (o (ValInvImpTheory.evalGtIdentity b (u (ValInvImpTheory.finrankEqSubmodule b (j := 0) (le_refl Z) (c.natAbsLeSubgroup.trans hInlEqBy_3)) (by omega))
        (ValInvImpTheory.finrankEqSubmodule b (ValInvImpTheory.evalGtIdentity b (ValInvImpTheory.coeffEqSupport b (by norm_num)) (ValInvImpTheory.evalGtIdentity b f1 f1)) (u (ValInvImpTheory.finrankEqSubmodule b (j := 0) hInlEqBy_3 (ValInvImpTheory.coeffEqSupport b (by norm_num))) (by omega))))),
    by positivity, o (ValInvImpTheory.ad b (u (ValInvImpTheory.evalGtIdentity b (ValInvImpTheory.evalGtIdentity b f1 f1) (u f1 (by omega))) (by omega))
      (ValInvImpTheory.evalGtIdentity b (ValInvImpTheory.evalGtIdentity b (ValInvImpTheory.evalGtIdentity b f1 (rBound_3 1 Z)) (u f1 (by omega))) (u f1 (by omega)))), fun Ξ t => sMemEval c h p.lie cn kroneckerMapEqTrace withLpEqStar lv.2.1 matrixInProof_58 differentiableOnIdentity n'
        (fun j => Nat.mul_le_mul_right _ (al j)) (fun β i => ?_) t fun j => ?_⟩
  · rw [Subgroup.inf_relIndex_right]
    exact ⟨Subgroup.relIndex_iInf_ne_zero fun j => (totalDegreeIffEval j).1, (Subgroup.relIndex_iInf_le _).trans ((Finset.prod_le_pow_card _ _ _
      fun j _ => (totalDegreeIffEval j).2.trans ((l1 j).2.2.trans r2)).trans_eq (by rw [Finset.card_fin]))⟩
  · refine ⟨la (Subgroup.mem_inf.1 i).2, fun j => ?_⟩
    obtain ⟨-, δ, d, k⟩ := normIff_5.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 i).1 j)
    exact ⟨δ, (l1 j).1 d, k, l2Impl j δ d⟩
  · obtain ⟨w, r, η, v, k⟩ := isHomogeneousIdentity j
    obtain ⟨f, x, y⟩ := existsMvPolynomialAeval k v (fun i : Ξ => matrixInProof_4 (π j) *ᵥ i.1) fun i => mvPolynomialIsHomogeneous_2 (c.h j) (t i.2)
    exact ⟨f, x, fun i m => y ⟨i, m⟩⟩
end PureShimuraBounds.CanonicalModels.DetZeroAddEqZeroIffNegEqTheory
