import P.DiophantineApplications.DirectionalValuations.PadicAlgClLogLtLog

noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers Classical
namespace baseSubalgebra

section Star
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
  (H : EtaleCoordinates l D z c) {a ρ : PadicAlgCl p} (h : IntegralIdentityLogCondition c a ρ) (o : Bool)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem mapZeroEq_4 (g : F) : logLeNatAbs (subInProof_6 H h o g) = logLeNatAbs (H.v a ρ g) := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero]
  · exact (primrecSuccEqN H h o hg).2.1

theorem primrecSuccEqN_4 {g : F} (hg : g ≠ 0) {n : ℤ} (hn : submoduleInProof_25 H a ρ o g n) : primrecSucc (subInProof_6 H h o g) = n :=
  (primrecSuccEqN H h o hg).2.2.2 n hn

theorem primrecSuccEqZero_73 (t : K) : primrecSucc (subInProof_6 H h o (ι t)) = 0 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]; exact primrecSuccIdentity_9.2
  · exact primrecSuccEqN_4 H h o ((map_ne_zero _).2 ht) (submoduleInProof_136 H o t)

theorem oneStrictBound_62 {x : F} (hx : H.v a ρ x < 1) : subInProof_6 H h o x < 1 := by
  by_cases h0 : x = 0
  · rw [h0, map_zero]; exact zero_lt_one
  rw [← map_one (H.v a ρ), eqOrNeMapZeroLt H h0 one_ne_zero, map_one, primrecSuccIdentity_8.1] at hx
  rw [← not_le, primrecSuccIff_4 one_ne_zero (valueNeZero_175 _ h0), mapZeroEq_4, primrecSuccIdentity_8.1]
  rintro (h' | h')
  exacts [absurd h' hx.not_gt, absurd h'.1 hx.ne']

theorem primrecSuccIdentity_10 (w : Valuation F Γ) {s : F} (hs : s ≠ 0) (n : ℤ) : primrecSucc (w (s ^ n)) = n * primrecSucc (w s) := by
  induction n using Int.induction_on with
  | zero => simp [primrecSuccIdentity_8.2]
  | succ n ih =>
    rw [zpow_add_one₀ hs, map_mul, (mulEqPrimrecSucc (valueNeZero_175 _ (zpow_ne_zero _ hs)) (valueNeZero_175 _ hs)).2, ih]; ring
  | pred n ih =>
    rw [zpow_sub_one₀ hs, map_mul, (mulEqPrimrecSucc (valueNeZero_175 _ (zpow_ne_zero _ hs)) (valueNeZero_175 _ (inv_ne_zero hs))).2, ih,
      (mulBoundInvNeZeroEq w hs).2]; ring

theorem subLtOne_17 (g : F) (hg : subInProof_6 H h o g ≤ 1) : ∃ t : K, subInProof_6 H h o (g - ι t) < 1 := by
  rcases hg.lt_or_eq with hg | hg
  · exact ⟨0, by simpa using hg⟩
  have g0Impl : g ≠ 0 := fun e => by simp [e] at hg
  have s0 := algebraMapDistinct_4 H h a
  have topIdentity_2 : primrecSucc (subInProof_6 H h o (z - ι a)) ≠ 0 := by
    rw [primrecSuccEqN_4 H h o s0 (submoduleLtNorm H h o a)]
    have := norm_pos_iff.2 h.2.1
    cases o <;> simp [this]
  have key := adjoinEqTop H h (fun g => ∃ (t : K) (n : ℤ) (x : F), t ≠ 0 ∧ subInProof_6 H h o (x - 1) < 1 ∧
      g = ι t * (z - ι a) ^ n * x) (fun t ht => ⟨t, 0, 1, ht, by simp, by simp⟩) ?_
    (fun x hx => ⟨1, 0, x, one_ne_zero, oneStrictBound_62 H h o (hx a ρ h), by simp⟩) ?_ ?_ g g0Impl
  · obtain ⟨t, n, x, ht, hx, e⟩ := key
    have t0 : ι t ≠ 0 := (map_ne_zero _).2 ht
    have e1 : subInProof_6 H h o (ι t) * subInProof_6 H h o ((z - ι a) ^ n) = 1 := by
      rw [← hg, e, map_mul, map_mul, oneIdentity_102 _ hx, mul_one]
    have e2 := (mulEqPrimrecSucc (valueNeZero_175 (subInProof_6 H h o) t0) (valueNeZero_175 (subInProof_6 H h o) (zpow_ne_zero n s0))).2
    rw [e1, primrecSuccIdentity_8.2, primrecSuccEqZero_73, primrecSuccIdentity_10 _ s0, zero_add, eq_comm, mul_eq_zero] at e2
    obtain rfl := e2.resolve_right topIdentity_2
    rw [zpow_zero, map_one, mul_one] at e1
    refine ⟨t, ?_⟩
    rw [e, zpow_zero, mul_one, ← mul_sub_one, map_mul, e1, one_mul]
    exact hx
  · intro α
    rcases lt_trichotomy (subInProof_6 H h o (ι (a - α))) (subInProof_6 H h o (z - ι a)) with t | t | t
    · refine ⟨1, 1, 1 + ι (a - α) / (z - ι a), one_ne_zero, ?_, ?_⟩
      · rw [add_sub_cancel_left, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (valueNeZero_175 _ s0))).2 t
      · rw [map_one, one_mul, zpow_one, mul_add, mul_one, mul_div_cancel₀ _ s0, map_sub]; ring
    · exact absurd (t ▸ primrecSuccEqZero_73 H h o _) topIdentity_2
    · have t0 : ι (a - α) ≠ 0 := fun e => by rw [e, map_zero] at t; exact not_lt_zero' t
      refine ⟨a - α, 0, 1 + (z - ι a) / ι (a - α), (map_ne_zero ι).1 t0, ?_, ?_⟩
      · rw [add_sub_cancel_left, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (valueNeZero_175 _ t0))).2 t
      · rw [zpow_zero, mul_one, mul_add, mul_one, mul_div_cancel₀ _ t0, map_sub]; ring
  · rintro _ _ - - ⟨t, n, x, ht, hx, rfl⟩ ⟨t', n', x', ht', hx', rfl⟩
    refine ⟨t * t', n + n', x * x', mul_ne_zero ht ht', ?_, by rw [map_mul, zpow_add₀ s0]; ring⟩
    have e : x * x' - 1 = x * (x' - 1) + (x - 1) := by ring
    rw [e]
    exact Valuation.map_add_lt _ (by rw [map_mul, oneIdentity_102 _ hx, one_mul]; exact hx') hx
  · rintro _ - ⟨t, n, x, ht, hx, rfl⟩
    have x1 := oneIdentity_102 _ hx
    have x0 : x ≠ 0 := fun e => by simp [e] at x1
    refine ⟨t⁻¹, -n, x⁻¹, inv_ne_zero ht, ?_, by rw [map_inv₀, zpow_neg, mul_inv, mul_inv]⟩
    have e : x⁻¹ - 1 = -((x - 1) / x) := by field_simp; ring
    rw [e, Valuation.map_neg, map_div₀, x1, div_one]
    exact hx

include h in
theorem existsMapOne (g : F) : ∃ t : K, H.v a ρ g = H.v a ρ (ι t) := by
  by_cases g0Impl : g = 0
  · exact ⟨0, by simp [g0Impl]⟩
  refine adjoinEqTop H h (fun g => ∃ t : K, H.v a ρ g = H.v a ρ (ι t)) (fun t _ => ⟨t, rfl⟩) (fun α => ⟨_, valuationLtOne_29 H h α⟩)
    (fun x hx => ⟨1, by rw [oneIdentity_102 _ (hx a ρ h), map_one, map_one]⟩) ?_ ?_ g g0Impl
  · rintro x y - - ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s * t, by rw [map_mul, map_mul, map_mul, hs, ht]⟩
  · rintro x - ⟨s, hs⟩
    exact ⟨s⁻¹, by rw [map_inv₀, map_inv₀, map_inv₀, hs]⟩

variable (pick : PadicAlgCl p → PadicAlgCl p)
  (h1 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → ‖pick b - b‖ < ‖ρ‖ ∧ (subalgebraInProof c (pick b) ∨ pick b = 0))
  (h2 : ∀ b b', ‖b - b'‖ < ‖ρ‖ → pick b = pick b')

variable (a ρ) in
abbrev KillKillData : Type := Option {b : PadicAlgCl p // ‖b - a‖ ≤ ‖ρ‖ ∧ pick b = b}
def KillKillData.addBound_2 (d : KillKillData a ρ pick) : K := Option.elim d a (·.1)

include h h1 in
theorem KillKillData.subIff_2 (d : KillKillData a ρ pick) : IntegralIdentityLogCondition c (KillKillData.addBound_2 pick d) ρ ∧ ‖a - KillKillData.addBound_2 pick d‖ ≤ ‖ρ‖ := by
  rcases d with _ | ⟨b, hb, e⟩
  · exact ⟨h, by simp [KillKillData.addBound_2]⟩
  · have hb' : ‖a - b‖ ≤ ‖ρ‖ := by rwa [norm_sub_rev]
    have hi := (h1 b hb).2
    rw [e] at hi
    exact ⟨⟨hi, h.2.1, h.2.2.1, move h.2.2.2 hb'⟩, hb'⟩

def KillKillData.totalDegreeIffEval (b : K) : KillKillData a ρ pick := if hb : ‖b - a‖ ≤ ‖ρ‖ then
  some ⟨pick b, (triImpl _ b a).trans (max_le (h1 b hb).1.le hb), h2 _ _ (h1 b hb).1⟩ else none

def KillKillData.valuationInProof_2 (d : KillKillData a ρ pick) : Valuation F Γ := subInProof_6 H (KillKillData.subIff_2 h pick h1 d).1 (Option.isNone d)

include h2 in
theorem KillKillData.mprInProof (g : F) (hg : g ≠ 0) : (Function.support fun d => primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d g)).Finite ∧
    ∑ᶠ d, primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d g) = 0 := by
  have zero : ∀ g : F, (∀ d, primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d g) = 0) →
      (Function.support fun d => primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d g)).Finite ∧ ∑ᶠ d, primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d g) = 0 :=
    fun g e => by simp [e]
  refine adjoinEqTop H h (fun g => (Function.support fun d => primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d g)).Finite ∧
    ∑ᶠ d, primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d g) = 0) (fun t _ => zero _ fun d => primrecSuccEqZero_73 H _ _ t) (fun α => ?_)
    (fun x hx => zero _ fun d => (congrArg primrecSucc (oneIdentity_102 (KillKillData.valuationInProof_2 H h pick h1 d)
      (oneStrictBound_62 H (KillKillData.subIff_2 h pick h1 d).1 _ (hx _ _ (KillKillData.subIff_2 h pick h1 d).1)))).trans primrecSuccIdentity_8.2) ?_ ?_ g hg
  · have e : ∀ d, primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d (z - ι α)) = if Option.isNone d then
        (if ‖α - KillKillData.addBound_2 pick d‖ ≤ ‖ρ‖ then -1 else 0) else if ‖α - KillKillData.addBound_2 pick d‖ < ‖ρ‖ then 1 else 0 := fun d =>
      primrecSuccEqN_4 H (KillKillData.subIff_2 h pick h1 d).1 _ (algebraMapDistinct_4 H h α) (submoduleLtNorm H (KillKillData.subIff_2 h pick h1 d).1 _ α)
    by_cases hα : ‖α - a‖ ≤ ‖ρ‖
    · have sub : (Function.support fun d => primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d (z - ι α))) ⊆
          ({none, KillKillData.totalDegreeIffEval pick h1 h2 α} : Finset (KillKillData a ρ pick)) := by
        rintro (_ | ⟨b, hb, evalIdentity⟩) hd
        · simp
        · have : ‖α - b‖ < ‖ρ‖ := by_contra fun hn => hd ((e _).trans (if_neg hn))
          simp [KillKillData.totalDegreeIffEval, hα, h2 _ _ this, evalIdentity]
      refine ⟨(Finset.finite_toSet _).subset sub, ?_⟩
      have hp : ‖α - pick α‖ < ‖ρ‖ := by rw [norm_sub_rev]; exact (h1 α hα).1
      rw [finsum_eq_sum_of_support_subset _ sub, Finset.sum_pair (by simp [KillKillData.totalDegreeIffEval, hα]), e, e]
      simp [KillKillData.totalDegreeIffEval, KillKillData.addBound_2, hα, hp]
    · refine zero _ ?_
      rintro (_ | ⟨b, hb, evalIdentity⟩)
      · simp [e, KillKillData.addBound_2, hα]
      · have : ¬ ‖α - b‖ < ‖ρ‖ := fun hn => hα ((triImpl α b a).trans (max_le hn.le hb))
        simp [e, KillKillData.addBound_2, this]
  · rintro x y hx hy ⟨f1, s1⟩ ⟨f2, s2⟩
    have e : (fun d => primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d (x * y))) =
        fun d => primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d x) + primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d y) :=
      funext fun d => by rw [map_mul, (mulEqPrimrecSucc (valueNeZero_175 _ hx) (valueNeZero_175 _ hy)).2]
    beta_reduce
    rw [e, finsum_add_distrib f1 f2, s1, s2]
    exact ⟨(f1.union f2).subset (Function.support_add _ _), rfl⟩
  · rintro x hx ⟨f1, s1⟩
    have e : (fun d => primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d x⁻¹)) = fun d => -primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d x) :=
      funext fun d => (mulBoundInvNeZeroEq _ hx).2
    beta_reduce
    rw [e, finsum_neg_distrib, s1]
    exact ⟨f1.subset fun d hd e => hd (by simp only [e, neg_zero]), rfl⟩

theorem KillKillData.size (d : KillKillData a ρ pick) (g : F) : logLeNatAbs (KillKillData.valuationInProof_2 H h pick h1 d g) = logLeNatAbs (H.v a ρ g) := by
  rw [H.statement_eq_proof_type a ρ _ ρ h (KillKillData.subIff_2 h pick h1 d).1 rfl (KillKillData.subIff_2 h pick h1 d).2]
  exact mapZeroEq_4 H _ _ g

include h2 in
theorem KillKillData.funcGtCardIdentity (g : F) (hg : ∀ d, KillKillData.valuationInProof_2 H h pick h1 d g ≤ 1) : ∃ t : K, H.v a ρ (g - ι t) < 1 := by
  obtain ⟨t, ht⟩ : ∃ t : K, KillKillData.valuationInProof_2 H h pick h1 none (g - ι t) < 1 := subLtOne_17 H _ _ g (hg none)
  refine ⟨t, not_le.1 fun hn => ?_⟩
  have g0Impl : g - ι t ≠ 0 := fun e => by simp [e] at hn
  have addBound_2 : ∀ d, KillKillData.valuationInProof_2 H h pick h1 d (ι t) ≤ 1 := fun d => by
    have e : ι t = g - (g - ι t) := by ring
    have h0 : KillKillData.valuationInProof_2 H h pick h1 none (ι t) ≤ 1 := by
      rw [e]; exact Valuation.map_sub_le _ (hg none) ht.le
    by_cases t0 : ι t = 0
    · simp [t0]
    have o : ∀ d, primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d (ι t)) = 0 := fun d => primrecSuccEqZero_73 H _ _ t
    rw [primrecSuccIff_4 (valueNeZero_175 _ t0) one_ne_zero, KillKillData.size, o] at h0 ⊢
    exact h0
  rw [primrecSuccIff_4 one_ne_zero (valueNeZero_175 _ g0Impl), primrecSuccIdentity_8.1] at hn
  rw [← not_le, primrecSuccIff_4 one_ne_zero (valueNeZero_175 _ g0Impl), primrecSuccIdentity_8.1, primrecSuccIdentity_8.2, KillKillData.size, not_or, not_and, not_le] at ht
  have analyticAtInProof := (hn.resolve_left ht.1).1
  obtain ⟨f, s⟩ := KillKillData.mprInProof H h pick h1 h2 _ g0Impl
  have := single_le_finsum none f fun d => (primrecSuccIff_3 (valueNeZero_175 _ g0Impl) ((KillKillData.size H h pick h1 d _).trans analyticAtInProof.symm)).1
    (Valuation.map_sub_le _ (hg d) (addBound_2 d))
  exact absurd (ht.2 analyticAtInProof) (not_lt.2 (s ▸ this))

def KillKillData.star : DualNumberInProof p K F D where
  Dir := KillKillData a ρ pick
  finsuppStrictBound := H.v a ρ
  w := KillKillData.valuationInProof_2 H h pick h1
  δ0 := H.δ a
  δ d := H.δ (KillKillData.addBound_2 pick d)
  small := by
    have := algebraMapStrictBound H.tosubmoduleInProof_22 a ρ (s := (p : K)) (t := 1) (by
      rw [padicAlgClIdentity_4, norm_one]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
    simpa using this
  hPrimrecSuccEqZero := H.real a ρ
  size := KillKillData.size H h pick h1
  const d t := primrecSuccEqZero_73 H _ _ t
  scale := existsMapOne H h
  value d g hg := subLtOne_17 H _ _ g hg
  fin g := by
    by_cases g0Impl : g = 0
    · simp [g0Impl, primrecSuccIdentity_9.2]
    · exact (KillKillData.mprInProof H h pick h1 h2 g g0Impl).1
  sum g := by
    by_cases g0Impl : g = 0
    · simp [g0Impl, primrecSuccIdentity_9.2]
    · exact (KillKillData.mprInProof H h pick h1 h2 g g0Impl).2
  regular := KillKillData.funcGtCardIdentity H h pick h1 h2
  subgroupEquivIdentity := H.ap a ρ h
  ap d := mulMaxMapMul H _ _
  compat d := H.compat a _ ρ h (KillKillData.subIff_2 h pick h1 d).1 (KillKillData.subIff_2 h pick h1 d).2
end Star

theorem starAddBound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D) (j : A.I)
    {a ρ : PadicAlgCl p} (h : IntegralIdentityLogCondition (A.c j) a ρ) (pick : PadicAlgCl p → PadicAlgCl p)
    (h1 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → ‖pick b - b‖ < ‖ρ‖ ∧ (subalgebraInProof (A.c j) (pick b) ∨ pick b = 0))
    (h2 : ∀ b b', ‖b - b'‖ < ‖ρ‖ → pick b = pick b') : Nonempty (DualNumberDirTopPortData A j a ρ pick) := by
  refine ⟨{
    S := KillKillData.star (A.H j) h pick h1 h2
    isMaximalIffAlgebraMap := KillKillData.addBound_2 pick
    top := none
    totalDegreeIffEval := KillKillData.totalDegreeIffEval pick h1 h2
    finsuppStrictBound := rfl
    side := fun d => ⟨?_, rfl⟩
    hTopEqA := rfl
    hTopDistinct := fun b hb => by rw [KillKillData.totalDegreeIffEval, dif_pos hb]; exact ⟨Option.some_ne_none _, rfl⟩
    all := ?_ }⟩
  · have key : NumberFieldCloseLogHeightSetupData A j (KillKillData.addBound_2 pick d) ρ (Option.isNone d) (KillKillData.valuationInProof_2 (A.H j) h pick h1 d) := fun g hg => by
      obtain ⟨-, e1, e2, -⟩ := primrecSuccEqN (A.H j) (KillKillData.subIff_2 h pick h1 d).1 (Option.isNone d) hg
      rw [submoduleInProof_25, ← e1] at e2
      exact e2
    convert key using 1
    · rcases d with _ | b
      · exact decide_eq_true rfl
      · exact decide_eq_false (Option.some_ne_none _)
    · rfl
  · rintro (_ | ⟨b, hb, e⟩) hd
    · exact absurd rfl hd
    · refine ⟨hb, ?_⟩
      show _ = KillKillData.totalDegreeIffEval pick h1 h2 b
      rw [KillKillData.totalDegreeIffEval, dif_pos hb]
      exact congrArg some (Subtype.ext e.symm)

end baseSubalgebra

end Arithmetic.PadicValuationGraphs
