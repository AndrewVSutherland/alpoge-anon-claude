import P.TranscendenceValuations.ProjectiveEndomorphisms.BindCondition
import P.TranscendenceValuations.ProjectiveEndomorphisms.SubmoduleSystem
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace DynamicalSmallPoints
open MvPolynomial hiding funext
open Matrix ProjectiveDynamics Filter
open Module (finrank)
noncomputable section
variable {K : Type} [Field K] [NumberField K] {N e k : ℕ} {f : EncPrimrecCondition K N e} {ε ε' : ℝ}

theorem aNonpos {a C : ℝ} (e2 : 2 ≤ e) (h : ∀ n, ∃ m, n ≤ m ∧ (e : ℝ) ^ m * a ≤ C) : a ≤ 0 := not_lt.1 fun a0 => by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / a)
  obtain ⟨m, l, h⟩ := h n
  exact (((le_div_iff₀ a0).2 h).trans_lt hn).not_ge (by exact_mod_cast l.trans (Nat.lt_pow_self e2).le)
theorem arithmeticActionLeC (f : EncPrimrecCondition K N e) : ∃ C, ∀ z, |ht (f.arithmeticActionImpl z) - e * ht z| ≤ C := by
  obtain ⟨C, h⟩ := FunctionFieldHeights.logHeightLeC f.F e f.hom f.wEqZero
  refine ⟨C / finrank ℚ K, fun z => ?_⟩
  rw [ht, ht, ← mul_div_assoc, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h z) (finrankStrictBound_2 K).le
theorem impGcongrSubset (h : ε ≤ ε') : arithmeticActionSubring f ε ⊆ arithmeticActionSubring f ε' := fun _ a => ⟨a.1, a.2.imp fun _ b n => (b n).trans (by gcongr)⟩
theorem arithmeticActionMembership_20 (n : ℕ) (h : (e ^ n : ℕ) * ε ≤ ε') : ∀ x ∈ arithmeticActionSubring f ε, (f.isHomogeneousEqMatrix n).arithmeticActionImpl x ∈ arithmeticActionSubring f ε' := fun x a =>
  impGcongrSubset h ⟨EncPrimrecCondition.arithmeticActionNeZero _ a.1, a.2.imp fun _ b m => by
    rw [EncPrimrecCondition.arithmeticActionIdentity_35, ← Function.iterate_add_apply]
    exact (b _).trans_eq (by push_cast; ring)⟩
theorem oneNeZeroOneSmul_5 (n : ℕ) (h : (e ^ n : ℕ) * ε ≤ ε') : (f.isHomogeneousEqMatrix n).IdealMvPolynomialBaseDenData (arithmeticActionSubring f ε) (arithmeticActionSubring f ε') := fun x a =>
  ⟨1, one_ne_zero, by rw [one_smul]; exact arithmeticActionMembership_20 n h x a⟩
theorem uNeIdeal_2 (h : e * ε ≤ ε') : f.IdealMvPolynomialBaseDenData (arithmeticActionSubring f ε) (arithmeticActionSubring f ε') := fun x a => by
  simpa [EncPrimrecCondition.arithmeticActionIdentity_35] using oneNeZeroOneSmul_5 1 (by rwa [pow_one]) x a
theorem smulNeZeroImpMem {c : K} (h : c ≠ 0) : ∀ x ∈ arithmeticActionSubring f ε, c • x ∈ arithmeticActionSubring f ε := fun x a => ⟨smul_ne_zero h a.1, a.2.imp fun _ b n => by
  rw [← EncPrimrecCondition.arithmeticActionIdentity_35, EncPrimrecCondition.actIdentity, logIdentity_2, logHeightSmulEqLogHeightLogHeightEq _ (pow_ne_zero _ h), EncPrimrecCondition.arithmeticActionIdentity_35]; exact b n⟩
theorem conjIdentity_2 (u : GL (Fin (N + 1)) K) : arithmeticActionSubring (f.conj u u) ε = (u.1 *ᵥ ·) '' arithmeticActionSubring f ε := by
  have i := mulVec_injective_iff_isUnit.2 u.isUnit
  ext y
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u.isUnit y
  have s := fun n => Function.Semiconj.iterate_right (f := u.1.mulVec) (fun x => (f.conjEqMatrix u u x).symm) n x
  refine Iff.trans ?_ i.mem_set_image.symm
  obtain ⟨C, h⟩ := arithmeticActionLeC (EncPrimrecCondition.natDegreeNeEval u)
  simp only [EncPrimrecCondition.arithmeticActionIdentity_33, Nat.cast_one, one_mul, abs_le] at h
  simp only [arithmeticActionSubring, Set.mem_ofPred_eq, ← s, i.ne_iff' (mulVec_zero _)]
  exact and_congr_right fun _ => ⟨fun ⟨c, a⟩ => ⟨c + C, fun n => by linarith [a n, (h (f.arithmeticActionImpl^[n] x)).1]⟩,
    fun ⟨c, a⟩ => ⟨c + C, fun n => by linarith [a n, (h (f.arithmeticActionImpl^[n] x)).2]⟩⟩
theorem arithmeticActionSucc_2 (e2 : 2 ≤ e) {C : ℝ} (C0 : 0 ≤ C) (h : ∀ z, z ≠ 0 → e * ht z ≤ ht (f.arithmeticActionImpl z) + C) : SubmoduleCondition (C + ε) (arithmeticActionSubring f ε) := by
  rintro x ⟨a, c, b⟩
  have e1 : (2 : ℝ) ≤ e := by exact_mod_cast e2
  have s : ∀ n, (e : ℝ) ^ n * (ht x - C) ≤ ht (f.arithmeticActionImpl^[n] x) - C := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      linarith [h _ (EncPrimrecCondition.arithmeticActionIdentity_35 f n x ▸ EncPrimrecCondition.arithmeticActionNeZero _ a), mul_le_mul_of_nonneg_left ih e.cast_nonneg,
        mul_le_mul_of_nonneg_right e1 C0]
  exact ⟨a, sub_nonpos.1 (aNonpos (C := c) e2 fun n => ⟨n, le_rfl, by linarith [s n, b n]⟩)⟩
theorem existsExistsNatGeAbsNonneg (e2 : 2 ≤ e) : ∃ U : ℕ, SubmoduleCondition U (arithmeticActionSubring f ε) := by
  obtain ⟨C, h⟩ := arithmeticActionLeC f
  obtain ⟨U, hU⟩ := exists_nat_ge (C + ε)
  exact ⟨U, fun x a => ⟨a.1, (arithmeticActionSucc_2 e2 ((abs_nonneg _).trans (h 0))
    (fun z _ => neg_le_sub_iff_le_add.1 (abs_le.1 (h z)).1) x a).2.trans hU⟩⟩
theorem matrixLeAddRight (e2 : 2 ≤ e) {V : ℝ} (valueEqZero_27 : 0 ≤ V) (h : e * ε ≤ ε') (h' : ε ≤ ε') (o : subalgebraMvPolynomial k (arithmeticActionSubring f ε') fun x => ht x ≤ V)
    (g : GeneralPositionImpl (2 * (ProjectiveDynamics.X.submoduleInProof_8 N e + e) + (k + e * k)) (arithmeticActionSubring f ε)) : SubmoduleCondition (coeffEqSupport N (ProjectiveDynamics.X.submoduleInProof_8 N e + e) * (V + 1) + 1) (arithmeticActionSubring f 1) :=
  arithmeticActionSucc_2 e2 (by positivity) fun _ => mulLeArithmeticAction (Y := {x ∈ arithmeticActionSubring f ε' | ht x ≤ V}) (fun i => by
      obtain ⟨A, -, w⟩ := ProjectiveDynamics.X.matrixInProof_125 f (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (fun _ a => a.2.2)
    (g.aevalIdentity_24 ((o.mono le_rfl (impGcongrSubset h') fun _ _ => id).depGt ((uNeIdeal_2 h).pull (by omega) o))) (fun _ a => ⟨a.1.1, a.2.1⟩)
    fun _ a => ⟨a.1.1, a.2⟩

def ProjectiveEndomorphism.xIdentity_2 (f : ProjectiveEndomorphism K N e) : EncPrimrecCondition K N e := ⟨f.F, f.hom, f.no_common_zero⟩
theorem xMemXIdentity (e2 : 2 ≤ e) (f : ProjectiveEndomorphism K N e) {x : MvPolynomialCarrier K N} (x0 : x ≠ 0) : x ∈ arithmeticActionSubring f.xIdentity_2 (f.canon x) := by
  obtain ⟨C, h⟩ := FunctionFieldHeights.logHeightLeC f.F e f.hom f.no_common_zero
  have C0 := (abs_nonneg _).trans (h 0)
  have e1 : (2 : ℝ) ≤ e := by exact_mod_cast e2
  have p : ∀ n, (0 : ℝ) < e ^ n := fun n => by positivity
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, H = fun n => Height.logHeight (f.arithmeticActionImpl^[n] x) := ⟨_, rfl⟩
  replace h : ∀ n, -C ≤ H (n + 1) - e * H n ∧ H (n + 1) - e * H n ≤ C := fun n => by
    simp only [hH, Function.iterate_succ_apply']; exact abs_le.1 (h _)
  have m : Monotone fun n => (H n - C) / e ^ n := monotone_nat_of_le_succ fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (by linarith)).2
      (by linarith [(h n).1, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have a : Antitone fun n => (H n + C) / e ^ n := antitone_nat_of_succ_le fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith)).2
      (by linarith [(h n).2, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have b : BddAbove (Set.range fun n => (H n - C) / e ^ n) := ⟨_, Set.forall_mem_range.2 fun n =>
    (div_le_div_of_nonneg_right (by linarith) (p n).le).trans (a n.zero_le)⟩
  have t := (tendsto_atTop_ciSup m b).add ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans_le e1)).const_div_atTop C)
  simp only [← add_div, sub_add_cancel, add_zero] at t
  have := fun n => (div_le_iff₀ (p n)).1 ((le_ciSup b n).trans_eq t.limUnder_eq.symm)
  subst hH
  exact ⟨x0, C, fun n => (div_le_self (Height.logHeight_nonneg _) (Nat.one_le_cast.2 Module.finrank_pos)).trans
    (sub_le_iff_le_add.1 (this n))⟩
theorem integrableOnGtRel : BindCondition := fun top => by
  refine ⟨fun N δ n d => ?_, fun N δ n d => (top N δ n d).imp fun c h => h.imp fun κ h K _ _ f => ?_⟩
  · obtain ⟨c, κ, h⟩ := top N δ n d
    refine ⟨c + 1, κ, fun K _ _ f => ?_⟩
    have l := Nat.mul_le_mul_right (finrank ℚ K ^ κ) c.le_succ
    have p : (0 : ℝ) < ((c + 1) * finrank ℚ K ^ κ : ℕ) := Nat.cast_pos.2 (mul_pos c.succ_pos (pow_pos Module.finrank_pos _))
    obtain ⟨G, m, a, b, c, z⟩ := not_not.1 (h K f.xIdentity_2 _ ((mul_inv_le_iff₀ p).2 (by rw [one_mul]; exact Nat.cast_le.2 l)))
    exact ⟨G, m, a, b, c.trans l, fun x y w => by_contra (z x (impGcongrSubset
      (((le_div_iff₀' p).2 w).trans_eq (one_div _)) (xMemXIdentity d f y)))⟩
  · obtain ⟨G, m, a, b, c, z⟩ := not_not.1 (h K f.xIdentity_2 0 (by simp))
    obtain ⟨U, hU⟩ := lowEqZero_2 (f := f.xIdentity_2) d
    exact ⟨G, m, a, b, c, fun x y w => by_contra (z x ⟨y, U, fun n => by
      rw [zero_mul, zero_add, ← EncPrimrecCondition.arithmeticActionIdentity_35]; exact (hU _ (arithmeticActionMemSubmoduleSystem n x ⟨y, w⟩)).2⟩)⟩

end
end DynamicalSmallPoints
