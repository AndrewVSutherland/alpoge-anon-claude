module

public import P.ResidueGeometry.GroupActionModules.FrangeAct
public import P.ResidueGeometry.GroupActionModules.Low
import P.ResidueGeometry.GroupActionModules.DomLCongrSingleK

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.DisjointEraseApplyTheory
open ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {a b c d i : ℕ} {k : ℕ →₀ ℤ} {N N' : subringInProof_5 p m} {u v : VectorModPow p m}
  {s q : ZMod (p ^ (m + 1))}

theorem mulIdentity_106 (g g' : stableGLModPow p m) (v : VectorModPow p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem aevalIdentityIdentity_3 (g : stableGLModPow p m) (v : VectorModPow p m) : valuationStrictBound g (aevalIdentity_2 v) = aevalIdentity_2 (g.1 v) := PrimePowerModules.aevalIdentityIdentity_3 g v

private theorem submoduleEqN_4 (h : ∀ v ∈ N, v a • u.erase a ∈ N) : valuationStrictBound (submoduleInProof_42 a u) N = N :=
  submoduleLinearEquivEq fun v => ⟨fun hvImpl => by simpa [submoduleEqErase] using N.sub_mem hvImpl (h _ hvImpl),
    fun hvImpl => N.add_mem hvImpl (h v hvImpl)⟩

theorem submoduleEqN (u : VectorModPow p m) (h : N ≤ hyp 1 a) : valuationStrictBound (submoduleInProof_42 a u) N = N :=
  submoduleEqN_4 fun v hvImpl => by simp [subgroupZModIff.1 (h hvImpl)]

theorem submoduleEqN_3 (h : ∀ v ∈ N, v a • u.erase a ∈ N) : valuationStrictBound (submoduleInProof_42 a u) N = N := submoduleEqN_4 h

theorem submoduleInProof_133 (h : k b = k a) (q : ZMod (p ^ (m + 1))) :
    SubringSubmoduleSubfieldCondition (submoduleInProof_42 a (q • basisVec b : VectorModPow p m)) k k :=
  PrimePowerModules.submoduleInProof_133 (valueEqZero_110.2 fun l hl => by
    rcases eq_or_ne l b with rfl | hb
    · exact absurd h hl
    · simp [Finsupp.erase_apply, Finsupp.single_apply, hb.symm])

theorem leAntisymmLeISupOfLe {w : ℤ} (h : N ≤ subringInProof_44 p m k w) : ConstantHAbcStatementCondition k N := PrimePowerModules.leAntisymmLeISupOfLe h

theorem leAntisymmSupLe_2 (h : ConstantHAbcStatementCondition k N) (h' : ConstantHAbcStatementCondition k N') : ConstantHAbcStatementCondition k (N ⊔ N') :=
  le_antisymm (sup_le (h.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left))
    (h'.le.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right)))
    (iSup_le fun _ => inf_le_left)

theorem finsuppSingle_15 (h : N ≤ hyp 1 a) : ConstantHAbcStatementCondition (Finsupp.single a 1) N :=
  leAntisymmLeISupOfLe (w := 0) fun v hvImpl => valueEqZero_110.2 fun l hl => by
    have := subgroupZModIff.1 (h hvImpl)
    by_cases e : a = l <;> simp_all [Finsupp.single_apply]

theorem finsuppSingle_20 (k : ℕ →₀ ℤ) (q : ZMod (p ^ (m + 1))) (a : ℕ) :
    ConstantHAbcStatementCondition k (aevalIdentity_2 (q • basisVec a : VectorModPow p m)) :=
  leAntisymmLeISupOfLe ((Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ q (Finsupp.single_mem_supported _ _ (rfl : k a = k a))))

theorem inlIdentity_26 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : primrecGtUnpair_2 i a b s =
    aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) ^ i • (basisVec a + s • basisVec b)) ⊔
      aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • basisVec b) := by
  simp only [primrecGtUnpair_2, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem aevalIdentity_141 (v : VectorModPow p m) : (aevalIdentity_2 v).FG := Submodule.fg_span_singleton v
theorem aevalIdentitySup (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : (primrecGtUnpair_2 i a b s).FG := (aevalIdentity_141 _).sup (aevalIdentity_141 _)
theorem aevalIdentityBound (h : v c = 0) : aevalIdentity_2 v ≤ hyp 1 c :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (subgroupZModIff.2 h)
theorem supLeLe_2 (ha : c ≠ a) (hb : c ≠ b) : primrecGtUnpair_2 i a b s ≤ hyp 1 c :=
  sup_le (aevalIdentityBound (by simp [Finsupp.single_apply, ha.symm, hb.symm]))
    (aevalIdentityBound (by simp [Finsupp.single_apply, hb.symm]))

theorem zMod_93 (k : ℕ →₀ ℤ) : ConstantHAbcStatementCondition k (primrecGtUnpair_2 i a b (0 : ZMod (p ^ (m + 1)))) := by
  rw [inlIdentity_26, zero_smul, add_zero]
  exact leAntisymmSupLe_2 (finsuppSingle_20 _ _ _) (finsuppSingle_20 _ _ _)

theorem submoduleEqAdd (h : a ≠ b) (s q : ZMod (p ^ (m + 1))) :
    valuationStrictBound (submoduleInProof_42 a (q • basisVec b)) (primrecGtUnpair_2 i a b s) = primrecGtUnpair_2 i a b (s + q) := by
  rw [inlIdentity_26, inlIdentity_26, submoduleMapSupEq, aevalIdentityIdentity_3, aevalIdentityIdentity_3]
  congr 2 <;> simp [submoduleEqErase, Finsupp.erase_single_ne h, Finsupp.single_apply, h, h.symm] <;>
    module

def natDegreeNeEval_2 (q : ZMod (p ^ (m + 1))) (c d : ℕ) : subringInProof_5 p m := aevalIdentity_2 (q • basisVec c) ⊔ aevalIdentity_2 (q • basisVec d)

theorem aevalIdentitySup_2 : (natDegreeNeEval_2 q c d).FG := (aevalIdentity_141 _).sup (aevalIdentity_141 _)
theorem finsuppSingleSupLe (k : ℕ →₀ ℤ) : ConstantHAbcStatementCondition k (natDegreeNeEval_2 q c d) :=
  leAntisymmSupLe_2 (finsuppSingle_20 _ _ _) (finsuppSingle_20 _ _ _)
theorem supLeSubmoduleSubfieldLe (hc : a ≠ c) (hd : a ≠ d) : natDegreeNeEval_2 q c d ≤ hyp 1 a :=
  sup_le (aevalIdentityBound (by simp [Finsupp.single_apply, hc.symm]))
    (aevalIdentityBound (by simp [Finsupp.single_apply, hd.symm]))
theorem aevalIdentityIffZMod {w : VectorModPow p m} :
    w ∈ aevalIdentity_2 u ⊔ aevalIdentity_2 v ↔ ∃ x y : ZMod (p ^ (m + 1)), x • u + y • v = w := by
  rw [← Submodule.mem_span_pair, Submodule.span_insert]
theorem oneSmulSupLeSupLe : natDegreeNeEval_2 q c d ≤ natDegreeNeEval_2 1 c d := by
  simp only [natDegreeNeEval_2, one_smul]
  exact sup_le_sup (Submodule.span_singleton_smul_le _ _ _) (Submodule.span_singleton_smul_le _ _ _)

theorem submoduleSubfieldIff (h : c ≠ d) : v ∈ natDegreeNeEval_2 1 c d ↔ v c • basisVec c + v d • basisVec d = v := by
  rw [natDegreeNeEval_2, aevalIdentityIffZMod]
  refine ⟨?_, fun e => ⟨_, _, by simpa using e⟩⟩
  rintro ⟨x, y, rfl⟩
  simp [Finsupp.single_apply, h, h.symm]

theorem isComplSubring (h : c ≠ d) : IsCompl (natDegreeNeEval_2 1 c d : subringInProof_5 p m) (hyp 1 c ⊓ hyp 1 d) := by
  refine ⟨Submodule.disjoint_def.2 fun v hvImpl hv' => ?_,
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun v => ?_)⟩
  · obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv'
    rw [← (submoduleSubfieldIff h).1 hvImpl, subgroupZModIff.1 h1, subgroupZModIff.1 h2]
    simp
  · refine Submodule.mem_sup.2 ⟨v c • basisVec c + v d • basisVec d, (submoduleSubfieldIff h).2 ?_,
      v - (v c • basisVec c + v d • basisVec d), Submodule.mem_inf.2 ⟨subgroupZModIff.2 ?_, subgroupZModIff.2 ?_⟩,
      add_sub_cancel _ _⟩ <;> simp [Finsupp.single_apply, h, h.symm]

theorem zModEqFinrankIdentity (c d i : ℕ) : (natDegreeNeEval_2 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d : subringInProof_5 p m) =
    ⨆ l ∈ ({c, d} : Finset ℕ), isHomogeneousMemAlgebraMap (ResidueGeometry.column 1 l) i := by
  rw [Finset.iSup_insert, Finset.iSup_singleton]
  rfl

theorem submoduleIdentity_64 (h : c ≠ d) : valuationStrictBound (submoduleInProof_42 c (basisVec d)) (natDegreeNeEval_2 q c d) = natDegreeNeEval_2 q c d :=
  submoduleEqN_3 fun v hvImpl => by
    obtain ⟨x, y, rfl⟩ := aevalIdentityIffZMod.1 hvImpl
    refine Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨x, ?_⟩)
    simp [Finsupp.erase_single_ne h, Finsupp.single_apply, h.symm]

structure SubIffFamCondition (a b c d : ℕ) : Prop where
  differentiableOnIdentity : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  toAffinePoint : b ≠ c
  valuationLePow : b ≠ d
  cd : c ≠ d

theorem SubIffFamCondition.symm (h : SubIffFamCondition a b c d) : SubIffFamCondition c d a b :=
  ⟨h.cd, h.ac.symm, h.toAffinePoint.symm, h.ad.symm, h.valuationLePow.symm, h.differentiableOnIdentity⟩
theorem existsEraseOfNotMemSupport (h : a ≠ b) : ∃ c d, SubIffFamCondition a b c d :=
  ⟨a + b + 1, a + b + 2, by constructor <;> omega⟩

private theorem SubIffFamCondition.evalIffFilter (h : SubIffFamCondition a b c d) : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    b ≠ a ∧ c ≠ a ∧ d ≠ a ∧ c ≠ b ∧ d ≠ b ∧ d ≠ c := by
  obtain ⟨_, _, _, _, _, _⟩ := h
  omega

def subgroupZMod_16 (q : ZMod (p ^ (m + 1))) (a b c d : ℕ) : stableGLModPow p m := submoduleInProof_42 c (q • basisVec a) * submoduleInProof_42 d (q • basisVec b)

theorem subgroupZModEqSubmoduleSubfield_3 (h : SubIffFamCondition a b c d) (v : VectorModPow p m) :
    (subgroupZMod_16 q a b c d).1 v = v + (v c * q) • basisVec a + (v d * q) • basisVec b := by
  simp [subgroupZMod_16, mulIdentity_106, submoduleEqErase, Finsupp.erase_single_ne, Finsupp.single_apply, h.evalIffFilter]
  module

theorem submoduleEqSubgroupZMod (h : SubIffFamCondition a b c d) :
    submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d) * subgroupZMod_16 q a b c d =
      subgroupZMod_16 q a b c d * (submoduleInProof_42 a (basisVec b) * submoduleInProof_42 c (basisVec d)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [mulIdentity_106, subgroupZModEqSubmoduleSubfield_3 h, submoduleEqErase, Finsupp.erase_single_ne, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne, smul_eq_mul, mul_one,
    mul_zero, add_zero, h.evalIffFilter, ne_eq, not_false_eq_true]
  module

theorem subgroupZModEqAevalIdentity (h : SubIffFamCondition a b c d) :
    valuationStrictBound (subgroupZMod_16 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (primrecGtUnpair_2 0 c d s) =
    aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) ^ i • (basisVec a + s • basisVec b) + (basisVec c + s • basisVec d)) ⊔
      aevalIdentity_2 ((p : ZMod (p ^ (m + 1))) ^ (i + 1) • basisVec b + (p : ZMod (p ^ (m + 1))) • basisVec d) := by
  rw [inlIdentity_26, submoduleMapSupEq, aevalIdentityIdentity_3, aevalIdentityIdentity_3, subgroupZModEqSubmoduleSubfield_3 h, subgroupZModEqSubmoduleSubfield_3 h]
  congr 2 <;> simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, h.evalIffFilter, ne_eq,
    not_false_eq_true] <;> module

theorem subgroupZModIdentity_2 (h : SubIffFamCondition a b c d) :
    ((valuationStrictBound (subgroupZMod_16 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (primrecGtUnpair_2 0 c d s)).map (continuousLinearMapProj c)).map (continuousLinearMapProj d) =
      primrecGtUnpair_2 i a b s := by
  rw [subgroupZModEqAevalIdentity h, inlIdentity_26]
  simp only [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3 <;> simp [continuousLinearMapProj, Finsupp.single_apply, h.evalIffFilter] <;> module

theorem aevalIdentityIdentity_39 (h : v ∈ N) : aevalIdentity_2 (u + v) ⊔ N = aevalIdentity_2 u ⊔ N :=
  le_antisymm
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self u) h)) le_sup_right)
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (by
      simpa using Submodule.sub_mem_sup (Submodule.mem_span_singleton_self (u + v)) h))
      le_sup_right)

theorem subgroupZModIdentity_4 (h : SubIffFamCondition a b c d) :
    valuationStrictBound (subgroupZMod_16 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (primrecGtUnpair_2 0 c d s) ⊔ natDegreeNeEval_2 1 c d =
      primrecGtUnpair_2 i a b s ⊔ natDegreeNeEval_2 1 c d := by
  have h1 : basisVec c + s • basisVec d ∈ natDegreeNeEval_2 1 c d := aevalIdentityIffZMod.2 ⟨1, s, by simp⟩
  have h2 : (p : ZMod (p ^ (m + 1))) • basisVec d ∈ natDegreeNeEval_2 1 c d :=
    aevalIdentityIffZMod.2 ⟨0, p, by rw [zero_smul, zero_add]; exact congrArg _ (one_smul _ _)⟩
  rw [subgroupZModEqAevalIdentity h, inlIdentity_26, sup_assoc, aevalIdentityIdentity_39 h2, sup_left_comm, aevalIdentityIdentity_39 h1, sup_left_comm,
    ← sup_assoc]

theorem zModDvdQ (hi : i ≤ m + 1) (h : q * (p : ZMod (p ^ (m + 1))) ^ i = 0) :
    (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) ∣ q := by
  have : p ^ (m + 1 - i) * p ^ i ∣ q.val * p ^ i := by
    rw [pow_sub_mul_pow p hi]
    exact (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast [ZMod.natCast_zmod_val]; exact h)
  obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_right (pow_pos (Fact.out : p.Prime).pos i) this
  exact ⟨t, by rw [← ZMod.natCast_zmod_val q, ht]; push_cast; rfl⟩

theorem subgroupZModEqZMod (h : SubIffFamCondition a b c d) (hi : i ≤ m) :
    valuationStrictBound (subgroupZMod_16 ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (primrecGtUnpair_2 0 c d s) ⊓ natDegreeNeEval_2 1 c d =
      natDegreeNeEval_2 ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d := by
  have hP : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
    exact_mod_cast ZMod.natCast_self (p ^ (m + 1))
  have hQP : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * (p : ZMod (p ^ (m + 1))) ^ i = 0 := by
    rw [pow_sub_mul_pow _ (by omega), hP]
  have hQ : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) = (p : ZMod (p ^ (m + 1))) ^ (m - i) * p := by
    rw [← pow_succ]; congr 1; omega
  have h2 : (p : ZMod (p ^ (m + 1))) ^ (m - i) * (p : ZMod (p ^ (m + 1))) ^ (i + 1) = 0 := by
    rw [← pow_add, show m - i + (i + 1) = m + 1 by omega, hP]
  rw [subgroupZModEqAevalIdentity h]
  refine le_antisymm ?_ (le_inf (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
    (aevalIdentityIffZMod.2 ⟨p ^ (m + 1 - i), -(s * p ^ (m - i)), by
      linear_combination (norm := module) hQP • (basisVec a + s • basisVec b) - h2 • (s • basisVec b) +
        hQ • (s • basisVec d)⟩))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (aevalIdentityIffZMod.2 ⟨0, p ^ (m - i), by
      linear_combination (norm := module) h2 • basisVec b - hQ • basisVec d⟩))) oneSmulSupLeSupLe)
  rintro w ⟨hw, hw'⟩
  obtain ⟨x, y, rfl⟩ := aevalIdentityIffZMod.1 hw
  have ha := congrArg (· a) ((submoduleSubfieldIff h.cd).1 hw')
  have hb := congrArg (· b) ((submoduleSubfieldIff h.cd).1 hw')
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, h.evalIffFilter, ne_eq,
    not_false_eq_true] at ha hb
  obtain ⟨x', rfl⟩ := zModDvdQ (by omega) ha.symm
  obtain ⟨z, hz⟩ := zModDvdQ (i := i)
    (q := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) * x' * s + y * (p : ZMod (p ^ (m + 1))))
    (by omega) (by linear_combination -hb)
  exact aevalIdentityIffZMod.2 ⟨x', z, by linear_combination (norm := module) -(hz • basisVec d) -
    hz • ((p : ZMod (p ^ (m + 1))) ^ i • basisVec b) - hQP • (z • basisVec b + x' • basisVec a)⟩

theorem disjointMonoLeftEq (h : SubIffFamCondition a b c d) : (primrecGtUnpair_2 i a b s ⊔ natDegreeNeEval_2 q c d) ⊓ natDegreeNeEval_2 1 c d = natDegreeNeEval_2 q c d := by
  rw [sup_comm, sup_inf_assoc_of_le _ oneSmulSupLeSupLe, disjoint_iff.1
    ((isComplSubring h.cd).disjoint.symm.mono_left
      (le_inf (supLeLe_2 h.ac.symm h.toAffinePoint.symm) (supLeLe_2 h.ad.symm h.valuationLePow.symm))), sup_bot_eq]

end ArithmeticProofFramework.PrimePowerModules.DisjointEraseApplyTheory
