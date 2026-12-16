module

public import P.ResidueGeometry.ResidueFamilies.SumLeData2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Lift
open RadialMetricAction IsCompleteCAT0

def subgroupInProof_23 {Γ : Type} (Z : MixedSampleSpace → Γ) (I : Finset MixedAlphabetIndex) : Subgroup mixedRenamingGroup where
  carrier := {g | moveVar g Z = Z ∧ Renaming g.1 I}
  mul_mem' hg hh := ⟨setoidIff_2.2 (mul_mem (setoidIff_2.1 hg.1) (setoidIff_2.1 hh.1)), hg.2.mul hh.2⟩
  one_mem' := ⟨rfl, Renaming.ackMembership I⟩
  inv_mem' hg := ⟨setoidIff_2.2 (inv_mem (setoidIff_2.1 hg.1)), hg.2.fderivIdentity⟩

theorem subgroupInProof_26 {Γ : Type} (Z : MixedSampleSpace → Γ) (I : Finset MixedAlphabetIndex) : Finite (subgroupInProof_23 Z I) :=
  have := subgroupEquiv_11 I
  Finite.of_injective (fun g : subgroupInProof_23 Z I => (⟨g.1.1, g.2.2⟩ : subgroupEquiv_7 I))
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X]
  [SMulCommClass mixedRenamingGroup ℝ≥0 X]

abbrev projInProof (S : Subgroup mixedRenamingGroup) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u

theorem mulActionFixedPoints (S : Subgroup mixedRenamingGroup) : IsClosedConvexNonempty {y : X | ∀ g ∈ S, g • y = y} :=
  (isClosedIdentity_2 (S : Set mixedRenamingGroup)).1.projIdentitySmul (isClosedIdentity_2 _).2

theorem distBound_59 (S : Subgroup mixedRenamingGroup) (u u' : X) : dist (projInProof S u) (projInProof S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (lipschitzWithProj (mulActionFixedPoints (X := X) S)).dist_le_mul u u'

theorem distBound_27 {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (projInProof (subgroupInProof_23 Z I) u) (projFixedByStabilizer Z u) ≤ ε := by
  obtain ⟨I, -, h⟩ := existsDistProj hZImpl u hε ∅
  refine eventually_atTop.2 ⟨I, fun I' hI' => ?_⟩
  have e : {y : X | ∀ g ∈ subgroupInProof_23 Z I', g • y = y} =
      {y | ∀ g : mixedRenamingGroup, moveVar g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun y => ⟨fun h g hg hr => h g ⟨hg, hr⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [projInProof, e]
  exact h I' hI'

def liftInProof_7 {S : Subgroup mixedRenamingGroup} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

theorem distLePow (S : Subgroup mixedRenamingGroup) [Fintype S] {u : X} {R : ℝ} (hu : radius u ≤ R) {N : ℕ}
    (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (spanToList (liftInProof_7 θ u) N) (projInProof S u) ^ 2) ≤ R ^ 2 / N := by
  have h0 : 0 ≤ radius u := dist_nonneg
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  exact (distLePow_16 S u hN).trans (by gcongr)

end Cone

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {C₀ : ℕ}

theorem unfoldExactsEq (P) {S : Subgroup mixedRenamingGroup} {N : ℕ} (θ : Fin N → S) (v : A.M.F) (i : ℕ) :
    A.reduceFiltration P (liftInProof_7 θ v i) = liftInProof_7 θ (A.reduceFiltration P v) i := by
  unfold liftInProof_7
  split_ifs
  exacts [resIdentity_7 P _ v, rfl]

private theorem powBoundInProof_183 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have x0 : 0 < l ^ c := pow_pos (by linarith) c
  have e : l ^ (5 * c + 1) = (l ^ c) ^ 5 * l := by rw [← pow_mul, pow_succ, mul_comm c]
  have inlInr_2 : 0 < N := by nlinarith [pow_pos x0 5]
  have key : 3 * (R ^ 2 / N) * (l ^ c) ^ 3 ≤ 1 := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_one inlInr_2]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hR 2) (pow_pos x0 3).le,
      pow_pos x0 5]
  rw [inv_pow, div_le_iff₀ (inv_pos.2 x0), show (l ^ c)⁻¹ ^ 2 * (l ^ c)⁻¹ = 1 / (l ^ c) ^ 3 by ring,
    le_div_iff₀ (by positivity)]
  exact key

theorem bLeIsRat_2 (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (c : ℕ) :
    ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (S : Subgroup mixedRenamingGroup) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (projInProof S v) ≤ 2 * s.tiImpl c ∧
      EvalGtNcardCondition (2 * s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J =>
        dist (A.reduceFiltration p.1 w) (projInProof S (A.reduceFiltration p.1 v)) ≤ 2 * s.tiImpl c := by
  obtain ⟨C', ops⟩ := bLeIsRat_3 hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [ops, cLeLam 3, antitoneStrictBound] with s ops hl ⟨_, _, pos, anti⟩ S _ v R B hvImpl hR hB
  have := Fintype.ofFinite S
  have normedFieldEqNorm := (hvImpl.range.filterLeB (subEqOne A)).1
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℕ, s.lam ^ (5 * c + 1) ≤ N ∧ (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have := Nat.ceil_lt_add_one (pow_pos (by linarith : (0 : ℝ) < s.lam) (5 * c + 1)).le
    have := one_le_pow₀ (n := 5 * c + 1) (by linarith : (1 : ℝ) ≤ s.lam)
    exact ⟨_, Nat.le_ceil _, by nlinarith [pow_succ s.lam (5 * c + 1)]⟩
  have inlInr_2 : 0 < N := Nat.cast_pos.1 ((pow_pos (by linarith) _).trans_le hN)
  have smImpl : 3 * (R ^ 2 / N) / s.tiImpl c ≤ s.tiImpl c ^ 2 :=
    powBoundInProof_183 hl (dist_nonneg.trans normedFieldEqNorm) hR hN
  have t1 : s.tiImpl c ≤ 1 := by simpa [Sc.tiImpl] using anti (Nat.zero_le c)
  have ltOfLeOfNeSubAddCancel : s.tiImpl (5 * c + 2) ≤ s.tiImpl c := anti (by omega)
  have sq : ∀ x : ℝ, x ^ 2 ≤ 3 * (R ^ 2 / N) / s.tiImpl c → 0 ≤ x → x ≤ s.tiImpl c := fun x hx h =>
    (pow_le_pow_iff_left₀ h (pos c).le two_ne_zero).1 (hx.trans smImpl)
  obtain ⟨θ, hOps, hθ⟩ := EvalGtNcardCondition.choice
    (fun θ : Fin N → S => dist (spanToList (liftInProof_7 θ v) N) (projInProof S v) ^ 2)
    (fun θ p => dist (spanToList (liftInProof_7 θ (A.reduceFiltration p.1 v)) N) (projInProof S (A.reduceFiltration p.1 v)) ^ 2)
    (fun _ => by positivity) (fun _ _ => by positivity) (distLePow S normedFieldEqNorm inlInr_2) (pos c)
    (EvalGtNcardCondition.filterCondition (le_refl 0) fun p => distLePow S ((resIdentity_2 p.1 v).2.trans_le normedFieldEqNorm) inlInr_2)
  obtain ⟨w, rat, isOpenMemTarget, algebraMapGt⟩ := ops (liftInProof_7 θ v) N R B inlInr_2
    (fun i hi => by rw [liftInProof_7, dif_pos hi]; exact hvImpl.g hA _) hN'
    (hR.trans (pow_le_pow_right₀ (by linarith) (by omega))) hB
  have pairIdentity := sq _ (hOps.trans (le_div_self (by positivity) (pos c) t1)) dist_nonneg
  refine ⟨w, rat, (dist_triangle _ _ _).trans (by linarith),
    (algebraMapGt.depGt hθ).mono (by linarith) fun p hp => ?_⟩
  rw [congrArg (spanToList · N) (funext (unfoldExactsEq p.1 θ v))] at hp
  linarith [sq _ hp.2 dist_nonneg,
    dist_triangle (A.reduceFiltration p.1 w) (spanToList (liftInProof_7 θ (A.reduceFiltration p.1 v)) N) (projInProof S (A.reduceFiltration p.1 v))]

end ArithmeticProofFramework.ResidueGeometry.Lift
