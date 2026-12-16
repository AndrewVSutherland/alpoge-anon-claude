import P.TranscendenceValuations.AckermannDegreeBounds.OptionEquivLeftSurjective
import P.TranscendenceValuations.ProjectiveEndomorphisms.Conv
import P.TranscendenceValuations.DualDerivationBases.ExistsNumberFieldMvPolynomial
set_option autoImplicit false

namespace SmallPointsDescent.Z
open EffectiveElimination EffectiveElimination.C Function
attribute [local irreducible] iteratedTower W T
variable {i c c' : ℕ} {f g : ℕ → ℕ}

theorem ackIdentity (i n x : ℕ) : (ack i)^[n] x ≤ ack (i + 1) (x + n) := by
  induction n with
  | zero => exact (lt_ack_right _ _).le
  | succ n ih => rw [iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right i ih
def Bd (i c : ℕ) (f : ℕ → ℕ) : Prop := ∀ x, f x ≤ (ack i)^[c] x
theorem Bd.comp (h : Bd i c f) (h' : Bd i c' g) : Bd i (c + c') fun x => f (g x) := fun x =>
  ((h _).trans ((ack_mono_right i).iterate c (h' x))).trans_eq (iterate_add_apply _ _ _ _).symm
theorem ackBound_9 (h : 3 ≤ i) (k x : ℕ) : iteratedTower k x ≤ (ack i)^[k] x := by
  induction k with
  | zero => rw [iteratedTower]; rfl
  | succ k ih =>
    rw [iterate_succ_apply', addEqPow]
    refine le_trans ?_ ((ack_mono_left _ h).trans (ack_mono_right i ih))
    have := Nat.one_le_two_pow (n := iteratedTower k x)
    show _ ≤ ack 3 _
    rw [ack_three, pow_add]
    omega
theorem containsSpecialLinearLeTrans (h : 3 ≤ i) (k : ℕ) : Bd i (k + 6) (T k) := fun x => by
  have b : ContainsSpecialLinearImpl (iteratedTower 5 x) := le_trans (by simp [iteratedTower]) (succPowLePowRightLe 5 x.zero_le)
  rw [T]
  exact ((succPowLePowRightLe k ((Le.add (j := 0) (Le.subInProof_2 (xBound 5 x)) (Le.mvPolynomialOfNat le_rfl) b).trans_eq (addIdentity_19 _ _ _))).trans_eq (addIdentity_19 _ _ _)).trans
    (ackBound_9 h _ _)
theorem Bd.valuationBound_10 (h : Bd i c f) (i3Impl : 3 ≤ i) (k : ℕ) (hc : c ≤ 65536 := by omega) : Bd (i + 1) (1 + (k + 2 + 6)) fun x => f^[T k x] x :=
  fun x => ((ackBound_7 (ack_mono_right i) h _ x).trans ((ackIdentity _ _ _).trans (ack_mono_right _ (cMFieldProperties 2 k ((Le.subInProof_2 (xBound_2 _ _)).add
    ((Le.mvPolynomialOfNat hc).mul (Le.subInProof_2 le_rfl))))))).trans (Bd.comp (c := 1) (f := ack (i + 1)) (fun _ => le_rfl) (containsSpecialLinearLeTrans (by omega) (k + 2)) x)
theorem ackBoundLeRfl : Bd 4 17 W := fun x => by
  rw [W]
  exact ((ackBound_9 le_rfl _ _).trans ((ackIdentity _ _ _).trans (ack_mono_right _ (cMFieldProperties 1 9 (Le.add Le.ackBound (Le.subInProof_2 le_rfl)))))).trans
    (Bd.comp (c := 1) (f := ack 4) (fun _ => le_rfl) (containsSpecialLinearLeTrans (by omega) 10) x)
theorem ackLeTrans (k x : ℕ) (h : k ≤ 10 := by omega) : T k x ≤ ack 6 x := by
  have a : x + (k + 6) ≤ ack 5 x := by
    refine le_trans ?_ ((ack_succ_right_le_ack_succ_left 3 (x + 1)).trans (ack_succ_right_le_ack_succ_left 4 x))
    have := Nat.lt_two_pow_self (n := x)
    rw [ack_three, add_assoc, add_assoc, pow_add]
    omega
  exact ((containsSpecialLinearLeTrans le_rfl k x).trans (ackIdentity _ _ _)).trans (((ack_mono_right 4 a).trans_eq (ack_succ_succ 4 x).symm).trans
    (ack_succ_right_le_ack_succ_left 5 x))

theorem ackBound {N δ d M : ℕ} (two : 2 ≤ δ) (d1 : 0 < d) (hM : M ≤ ((N + 1) * d) ^ d) :
    T 9 ((monotoneAffineHeight subMembership)^[M + 2] (M + δ + (d + 1))) + 2 ≤ ack 7 (N + δ + d) := by
  obtain ⟨n, hn⟩ : ∃ n, N + δ + d = n + 3 := Nat.exists_eq_add_of_le' (by omega)
  have b : Bd 5 _ (monotoneAffineHeight subMembership) := (containsSpecialLinearLeTrans (by omega) 12).comp ((ackBoundLeRfl.valuationBound_10 (by omega) 110).comp (containsSpecialLinearLeTrans (by omega) 40))
  replace hM : M ≤ T 4 (n + 3) := hM.trans (cMFieldProperties 4 0 ((((Le.subInProof_2 (cardLeMinpoly 0)).add Le.ackBound).mul (Le.subInProof_2 (cardLeMinpoly 0))).pow (Le.subInProof_2 (cardLeMinpoly 0))))
  rw [hn, ack_succ_succ, ack_succ_succ, ack_succ_succ]
  exact ((cMFieldProperties 1 9 ((Le.subInProof_2 le_rfl).add Le.ackBound) le_rfl).trans (ackLeTrans _ _)).trans (ack_mono_right _ (((ackBound_7 (ack_mono_right 5) b _ _).trans
    (ackIdentity _ _ _)).trans (ack_mono_right _ (((cMFieldProperties 3 4 ((((Le.subInProof_2 hM).add (Le.subInProof_2 (cardLeMinpoly 4))).add (Le.subInProof_2 (cardLeMinpoly 4))).add
      (Le.mul Le.ackBound ((Le.subInProof_2 hM).add Le.ackBound))) le_rfl).trans (ackLeTrans _ _)).trans (ack_mono_right _ (by
        have := add_lt_ack (6 + 1) n; omega))))))

open ProjectivizationRepTheory.KillingFormToSubmoduleCondition UniformBoundedness.S in
theorem top : HImageDisjointAckConditionCondition := fun red no N δ two K _ _ f => not_lt.1 fun h => by
  obtain ⟨M, hM, st⟩ := existsNumberFieldMvPolynomial_2 (k := FunctionFieldHeights.AlgebraicClosureCarrier) N (Module.finrank ℚ K)
  have b := ackBound two Module.finrank_pos hM
  generalize ack 7 _ = B at b h
  obtain ⟨b', rfl⟩ : ∃ b', B = b' + 1 := ⟨B - 1, by omega⟩
  obtain ⟨S⟩ := st δ (T 9 ((monotoneAffineHeight subMembership)^[M + 2] (M + δ + (Module.finrank ℚ K + 1)))) K f.F f.hom f.no_common_zero rfl ValuationHeightToolkit.affineHeightImpl _
    Height.logHeight_nonneg (fun e L hL => by
      choose P colIdentityMemValuationSubring BinaryPolynomialImpl using hL
      refine (ProjectivizationRepTheory.aevalIdentity_28 P colIdentityMemValuationSubring).imp fun C hC x => ?_
      rw [show L (UniformBoundedness.KillingFormToSubmoduleCondition.evalEqSum fun s j => e s (x j)) = _ from funext fun t => (BinaryPolynomialImpl t _).symm]
      refine (hC _).trans (add_le_add (mul_le_mul_of_nonneg_left ((affineHeightBound_4 _ _).trans_eq ?_) (Nat.cast_nonneg _)) le_rfl)
      rw [Finset.sum_congr rfl fun s _ => affineHeightEqHeight_3 (e s) x, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')])
    ((lt_of_le_of_lt (Nat.cast_le.2 (by omega)) h).trans_le (Set.encard_le_encard fun x hx => by
      obtain ⟨C, hC⟩ := overEqLift two f x.rep
      refine ProjectivizationRepTheory.subringInProof_5.mono Height.logHeight_nonneg (l := b') (by omega) ⟨(b' + 1) * C, fun n =>
        (mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans ?_⟩
      rw [mul_add, ← mul_assoc, ← Nat.cast_succ]
      exact add_le_add (mul_le_of_le_one_left (by positivity) hx) le_rfl))
  obtain ⟨_, _, k, D, o⟩ := red subMembership (fun _ _ h => powBoundInProof_284 (unfoldContainsSpecialLinearLe le_rfl h) h) (fun k => powBoundInProof_284 (Nat.zero_le _) le_rfl) M δ _ _ _ two le_rfl
    le_rfl S
  exact no _ _ _ D k o

open UniformBoundedness.S in
theorem uniform (h : Small) : Uniform := fun N δ two K _ _ f => le_trans (Set.encard_le_encard fun x ⟨m, n, c, l, e⟩ => by
  have a := congrArg f.canon e
  rw [canonIdentity f _ (left_ne_zero_of_smul (e.symm.trans_ne (arithmeticActionNeZero_2 f x.rep_nonzero n))), canonIdentity_2 f two, canonIdentity_2 f two] at a
  rw [Set.mem_setOf_eq, (mul_eq_mul_right_iff.1 a).resolve_left (pow_lt_pow_right₀ (by exact_mod_cast two) l).ne', mul_zero]
  exact zero_le_one) (h N δ two K f)
open UniformBoundedness.S in
theorem heightGap (h : Small) : HeightGap := fun N δ two K _ _ f x x0 valuationIdentity_7 => not_le.1 fun l => by
  replace h := h N δ two K f
  generalize ack 7 _ = B at h l
  have i : Injective fun j : Fin (B + 1) => Projectivization.mk K _ (arithmeticActionNeZero_2 f x0 j) :=
    Injective.of_lt_imp_ne fun a b r e => ((Projectivization.mk_eq_mk_iff' K _ _ _ _).1 e.symm).elim fun c e => valuationIdentity_7 ⟨a, b, c, r, e.symm⟩
  have := (i.encard_range.ge.trans (Set.encard_le_encard (Set.range_subset_iff.2 fun j => ?_))).trans h
  · simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
    omega
  obtain ⟨c, e⟩ := Projectivization.exists_smul_eq_mk_rep K _ (arithmeticActionNeZero_2 f x0 j)
  rw [Set.mem_setOf_eq, ← e, Units.smul_def, canonIdentity f _ c.ne_zero, canonIdentity_2 f two, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ?_ (ge_of_tendsto' (conv f two x) fun n =>
    div_nonneg (Height.logHeight_nonneg _) (by positivity))).trans l
  exact_mod_cast Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) j.is_le)

end SmallPointsDescent.Z
