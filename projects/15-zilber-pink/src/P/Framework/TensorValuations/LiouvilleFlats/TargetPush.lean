module

public import P.Framework.TensorValuations.LiouvilleFlats.TargetLeLog
public import P.Framework.TensorValuations.LiouvilleFlats.ExpLen

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks

noncomputable def euclideanSpaceSingle_2 (l : weierstrassCurveSubmodule) : EuclideanPlane := EuclideanSpace.single l.1 (if l.2 then 1 else -1)

namespace IntegralPushTheory

variable {m : ℕ}

def distBound_126 (m : ℕ) (e b : Bool) : TendstoFinsetSumCondition m := distBound_6 m (!b) (e != b)

def wittVector_3 (m : ℕ) (A : Type) [DecidableEq A] : (TendstoFinsetSumCondition m → Bool → A) → ℚ :=
  logIdentity (distBound_126 m) fun _ => A

def srcStrictBound (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] :
    (TendstoFinsetSumCondition m → (mvPolynomialMatrix (2 * m) → A) × (Bool → B)) → ℚ :=
  tensorKroneckerProduct (push elimCenterInvariant (evalIdentity_9 (2 * m) A)) (wittVector_3 m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem polynomialEqLog_2 [Nonempty A] (F : TensorValuation (TendstoFinsetSumCondition m)) :
    F.val (labelledTensor (wittVector_3 m A) id) = distBound_61 F.d * Real.log (Fintype.card A) := by
  simp [wittVector_3, F.logIdentity, Fintype.sum_bool, distBound_126, distBound_61, add_mul]

theorem logLePolynomial [Nonempty A] {g : ℕ} (F : TensorValuation P) (y : mvPolynomialMatrix g → P) :
    ∑ e : Fin 2 × Fin g,
        F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (labelledTensor (evalIdentity_9 g A) y) := by
  have h :=
    F.logIdentity (fun (e : Fin 2 × Fin g) (b : Bool) => ((e.1, b, e.2) : mvPolynomialMatrix g)) (fun _ => A) y
  exact h.symm.trans_le <| F.finrankBound (IsRationalTensorRestriction.sub' (fun (v : mvPolynomialMatrix g) x => x (v.1, v.2.2)) fun x =>
    if_congr ⟨fun h i j => (h (i, j)).symm, fun h (e : Fin 2 × Fin g) => (h e.1 e.2).symm⟩
      rfl rfl) y

theorem distIdentity_106 (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (withLpToLp (elimCenterInvariant (i, false, j))) (withLpToLp (elimCenterInvariant (i, true, j))) = 2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
  fin_cases i <;> simp [Fin.sum_univ_two, withLpToLp, elimCenterInvariant, Real.dist_eq] <;> field_simp <;> norm_num

theorem distEqMul_9 (hm : 0 < m) (a b : Bool) :
    dist (withLpToLp (distBound_6 m a b)) (withLpToLp (distBound_6 m (!a) (!b))) = 4 * √2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  cases a <;> cases b <;> simp [Fin.sum_univ_two, withLpToLp, distBound_6, Real.dist_eq] <;> field_simp <;>
    norm_num <;> nlinarith

theorem logLeComapSubmodule [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.comapSubmodule withLpToLp).val (labelledTensor (srcStrictBound m A B) id) := by
  have hl : evalIdentity_9 (2 * m) A ≠ 0 := fun h => by
    simpa [evalIdentity_9] using congrFun h fun _ => Classical.arbitrary A
  have hd : wittVector_3 m B ≠ 0 := fun h => by
    simpa [wittVector_3, logIdentity] using congrFun h fun _ _ => Classical.arbitrary B
  rw [srcStrictBound, (F.comapSubmodule withLpToLp).mul _ _ _ (pushNeZero hl elimCenterInvariant) hd, TensorValuation.push', polynomialEqLog_2]
  refine add_le_add ((le_of_eq ?_).trans (logLePolynomial _ _)) (le_of_eq ?_)
  · simp [F.d_eq_dist, distIdentity_106 hm]
    ring
  · have h1 := distEqMul_9 hm true true
    have h2 := distEqMul_9 hm true false
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    simp only [distBound_61, TensorValuation.comapSubmoduleIdentity_4, F.d_eq_dist, h1, h2]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem coeffEqMvPolynomial [Nonempty Q] (D : (weierstrassCurveSubmodule → Q) → ℚ) :
    ∃ D' : (weierstrassCurveSubmodule → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : TensorValuation P) (y : weierstrassCurveSubmodule → P), F.val (labelledTensor D' y) = F.val (labelledTensor D y) := by
  by_cases hD : D = 0
  · subst hD
    refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩,
      fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q, fun P F y => ?_⟩
    rw [F.zero]
    refine le_antisymm ?_ (F.valueNonneg_3 _)
    have := F.finrankBound (IsRationalTensorRestriction.sub' (S := (fun _ => 1 : (weierstrassCurveSubmodule → Q) → ℚ))
      (T := equalityTensor (A := Unit) (univ : Finset weierstrassCurveSubmodule)) (fun _ _ => ()) fun x => by simp [equalityTensor]) y
    rw [F.mvPolynomialIdentity] at this
    simpa using this
  · obtain ⟨q, hq, hi⟩ := cNeNatAbs D
    have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    exact ⟨_, hi, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def framePre (m : ℕ) (D : (weierstrassCurveSubmodule → Q) → ℚ) : (TendstoFinsetSumCondition m → Σ _ : LamDenseIsDenseLamData (2 * m), weierstrassCurveSubmodule → Q) → ℚ :=
  sumMemSubmodule (X := fun (_ : LamDenseIsDenseLamData (2 * m)) (_ : TendstoFinsetSumCondition m) => weierstrassCurveSubmodule → Q) fun α => push (target α) D

theorem integralFramePre {D : (weierstrassCurveSubmodule → Q) → ℚ} (h : Integral D) : Integral (framePre m D) := by
  exact Integral.sumMemSubmodule fun α => h.push (target α)

theorem framePreNeZero (hm : 0 < m) {D : (weierstrassCurveSubmodule → Q) → ℚ} (h : D ≠ 0) : framePre m D ≠ 0 := by
  have α : LamDenseIsDenseLamData (2 * m) := fun _ => ⟨0, by omega⟩
  exact (MaxCondition.subInProof_44 _ α).finrankBound.lamNeZero (pushNeZero h _)

theorem polynomialBound_13 (F : TensorValuation (TendstoFinsetSumCondition m)) (D : (weierstrassCurveSubmodule → Q) → ℚ) (α : LamDenseIsDenseLamData (2 * m)) :
    F.val (labelledTensor D (target α)) ≤ F.val (labelledTensor (framePre m D) id) := by
  exact (F.push' _ _ _).symm.trans_le (F.isEmptyOrNonemptyFinrankBoundLe (fun α : LamDenseIsDenseLamData (2 * m) => push (target α) D) id α)

theorem targetEqWithLp (hm : 0 < m) (α : LamDenseIsDenseLamData (2 * m)) (l : weierstrassCurveSubmodule) :
    withLpToLp (target α l) = euclideanSpaceSingle_2 l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  rcases l with ⟨j, _ | _⟩ <;> ext i <;> by_cases hi : i = j <;>
    simp [withLpToLp, target, euclideanSpaceSingle_2, hi, EuclideanSpace.single_apply] <;> field_simp <;> ring

end

def liouvilleInProof_71 (m : ℕ) : Finset (TendstoFinsetSumCondition m × TendstoFinsetSumCondition m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (distBound_6 m a b, distBound_6 m (!a) (!b))}

noncomputable def distInProof_3 (e : TendstoFinsetSumCondition m × TendstoFinsetSumCondition m) : ℝ := dist (withLpToLp e.1) (withLpToLp e.2)

theorem distPos (hm : 0 < m) : ∀ e ∈ liouvilleInProof_71 m, 0 < distInProof_3 e := by
  intro e he
  simp only [liouvilleInProof_71, Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine dist_pos.2 fun h => he.1 (funext fun i => Fin.ext ?_)
  have := congrArg (fun v : EuclideanPlane => v i) h
  simp [withLpToLp, hm.ne'] at this
  exact_mod_cast this

theorem injectivePos (hm : 0 < m) : (liouvilleInProof_71 m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => ⟨0, by omega⟩), ?_⟩
  simp only [liouvilleInProof_71, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => by simpa [Fin.ext_iff] using congrFun h 0, fun a b h => ?_⟩
  have := congrFun (congrArg Prod.fst h) 0
  cases a <;> simp [distBound_6, Fin.ext_iff] at this <;> omega

theorem evalIffInvNonneg (F : TensorValuation (TendstoFinsetSumCondition m)) {s : ℝ} (hs : 0 < s)
    (h : ∀ e ∈ liouvilleInProof_71 m, F.d e.1 e.2 ≤ s * distInProof_3 e) :
    DistBoundDistCondition (F.evalIff s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [TensorValuation.evalIffEqMul, inv_mul_le_iff₀ hs]
  by_cases he : p = q
  · subst he
    simp [F.valueEqZero_35]
  · exact h (p, q) (by simpa [liouvilleInProof_71, he] using hpq)

theorem valuationIdentity_23 (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (weierstrassCurveSubmodule → Q) → ℚ),
      (F.comapSubmodule withLpToLp).val (labelledTensor (framePre m D) id) ≤ F.val (labelledTensor D euclideanSpaceSingle_2) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.comapSubmodule withLpToLp).val (labelledTensor (expLen (liouvilleInProof_71 m) distInProof_3 u) id) ≤ u + c := by
  set K := ∑ v : TendstoFinsetSumCondition m, dist (withLpToLp (distBound_6 m false false)) (withLpToLp v)
  set L := ∑ e ∈ liouvilleInProof_71 m, distInProof_3 e
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hL0Impl : 0 ≤ L := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hS := Real.log_natCast_nonneg (Fintype.card (LamDenseIsDenseLamData (2 * m)))
  have hO := Real.log_natCast_nonneg (liouvilleInProof_71 m).card
  refine ⟨K * Real.log (Fintype.card (LamDenseIsDenseLamData (2 * m))) + L + K * Real.log (liouvilleInProof_71 m).card,
    fun F => ?_⟩
  have hg : (F.comapSubmodule withLpToLp).g id ≤ K :=
    ((F.comapSubmodule withLpToLp).sumBound_31 id (distBound_6 m false false)).trans (le_of_eq (by simp [F.d_eq_dist, K]))
  have eReal_11 := mul_nonneg hK0 hO
  have derivationInProof_134 := mul_nonneg hK0 hS
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · have hα : ∀ α : LamDenseIsDenseLamData (2 * m),
        (F.comapSubmodule withLpToLp).val (labelledTensor (push (target α) D) id) ≤ F.val (labelledTensor D euclideanSpaceSingle_2) := fun α => by
      rw [TensorValuation.push', TensorValuation.comapSubmoduleIdentity_14]
      simp only [Function.comp_def, id_eq, targetEqWithLp hm]
      exact (F.evalIdentity_10 (labelledTensor D euclideanSpaceSingle_2) _).le
    have h1 := (F.comapSubmodule withLpToLp).logBound_24 _ id (F.valueNonneg_3 (labelledTensor D euclideanSpaceSingle_2)) hα
    have := mul_le_mul_of_nonneg_right hg hS
    rw [framePre]
    linarith
  · have h2 := (F.comapSubmodule withLpToLp).polynomialExpLen hu hL0Impl (E := liouvilleInProof_71 m) (len := distInProof_3) fun e he =>
      ⟨distPos hm e he, Finset.single_le_sum (f := distInProof_3) (fun _ _ => dist_nonneg) he,
        by simp [F.d_eq_dist, distInProof_3]⟩
    have := mul_le_mul_of_nonneg_right hg hO
    linarith

end IntegralPushTheory

end ArithmeticProofFramework
