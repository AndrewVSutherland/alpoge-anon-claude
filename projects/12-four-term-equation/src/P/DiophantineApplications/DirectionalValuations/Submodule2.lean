import P.DiophantineApplications.DirectionalValuations.PadicAlgClLogLtLog

noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers Classical
namespace baseSubalgebra


theorem algebraMapEqOne_66 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  refine xEqOne_3 ?_ (hu.1 _) (hu.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact hc


theorem algebraMapNePrimrecSucc {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) {a : PadicAlgCl p} (ha : subalgebraInProof c a) (b : PadicAlgCl p) :
    H.u a (z - algebraMap (PadicAlgCl p) F b) ≠ 0 ∧
      primrecSucc (H.u a (z - algebraMap (PadicAlgCl p) F b)) = if b = a then 1 else 0 := by
  obtain ⟨hplImpl, h1⟩ := H.place a ha
  have hNeInProof : H.u a (z - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
    intro h0
    rw [h0, primrecSuccIdentity_9.2] at h1
    exact absurd h1 (by norm_num)
  by_cases hb : b = a
  · subst hb
    simp [hNeInProof, h1]
  · have hlt : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
      refine lt_of_le_of_ne ((primrecSuccIff_3 hNeInProof (hplImpl.1 _)).2 (by rw [h1]; norm_num)) ?_
      intro h
      rw [h, primrecSuccIdentity_8.2] at h1
      exact absurd h1 (by norm_num)
    have hc : H.u a (algebraMap (PadicAlgCl p) F (a - b)) = 1 :=
      algebraMapEqOne_66 hplImpl (sub_ne_zero.2 (Ne.symm hb))
    have e : z - algebraMap (PadicAlgCl p) F b =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - b) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hlt), hc, if_neg hb]
    exact ⟨one_ne_zero, primrecSuccIdentity_8.2⟩


section LogCondition_3
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : GenIndexLocRedData l D} {j : A.I}
  {a ρ : PadicAlgCl p} {o : Bool} {w : Valuation F Γ}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem SubmoduleMvPolynomialCondition.subIff_2 {c σ : K} (h : SubmoduleMvPolynomialCondition c a ρ true) (h1 : ‖ρ‖ < ‖σ‖) (h2 : ‖σ‖ < 1) : IntegralIdentityLogCondition c a σ := by
  have s0 : 0 < ‖σ‖ := (norm_nonneg _).trans_lt h1
  refine ⟨h.1, norm_pos_iff.1 s0, h2, ?_⟩
  rcases h.1 with hi | rfl
  · exact hi.2.elim (fun e => lt_max_of_lt_right (by simpa [e] using s0)) lt_max_of_lt_left
  · have := h.2.2
    rw [if_pos rfl, norm_zero, max_eq_right (norm_nonneg _)] at this
    exact lt_max_of_lt_right (this.2.trans_lt h1)

theorem NumberFieldCloseLogHeightSetupData.subInProof_8 (hw : NumberFieldCloseLogHeightSetupData A j a ρ o w) (h0 : ρ ≠ 0) {g : F} (hg : g ≠ 0) {r x : ℝ} {n : ℤ} (tendstoGtAtTop : 0 < r)
    (hr : if o then ‖ρ‖ < r else r < ‖ρ‖)
    (hvImpl : ∀ τ : K, min r ‖ρ‖ < ‖τ‖ → ‖τ‖ < max r ‖ρ‖ → IntegralIdentityLogCondition (A.c j) a τ ∧ logLeNatAbs ((A.H j).v a τ g) = x + n * Real.log ‖τ‖) :
    logLeNatAbs (w g) = x + n * Real.log ‖ρ‖ ∧ primrecSucc (w g) = if o then -n else n := by
  obtain ⟨ε, e, hs⟩ := hw g hg
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h0
  have e1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 e
  cases o
  · have hr : r < ‖ρ‖ := by simpa using hr
    rw [min_eq_left hr.le, max_eq_right hr.le] at hvImpl
    have q0 : 0 < ‖ρ‖ / Real.exp ε := by positivity
    have key : ∀ τ : K, max r (‖ρ‖ / Real.exp ε) < ‖τ‖ → ‖τ‖ < ‖ρ‖ →
        x + n * Real.log ‖τ‖ = logLeNatAbs (w g) - primrecSucc (w g) * (Real.log ‖ρ‖ - Real.log ‖τ‖) := fun τ t1 t2 => by
      rw [max_lt_iff] at t1
      have l1 := Real.log_lt_log (tendstoGtAtTop.trans t1.1) t2
      have l2Impl := Real.log_lt_log q0 t1.2
      rw [Real.log_div p0.ne' (Real.exp_ne_zero _), Real.log_exp] at l2Impl
      rw [← (hvImpl τ t1.1 t2).2, hs τ (hvImpl τ t1.1 t2).1 (by simpa using t2) (abs_lt.2 ⟨by linarith, by linarith⟩),
        abs_of_neg (by linarith), neg_sub]
    obtain ⟨τ, t1, t2⟩ := xLtNorm p _ _ (lt_max_of_lt_left tendstoGtAtTop) (max_lt hr (div_lt_self p0 e1))
    have t0 := (lt_max_of_lt_left tendstoGtAtTop).trans t1
    obtain ⟨τ', t3Impl, univPiFinset⟩ := xLtNorm p _ _ t0 t2
    have k1Impl := key τ t1 t2
    have k2Impl := key τ' (t1.trans t3Impl) univPiFinset
    have expLeNorm := Real.log_lt_log t0 t3Impl
    have : (primrecSucc (w g) : ℝ) = n := mul_right_cancel₀ (sub_pos.2 expLeNorm).ne' (by linarith)
    exact ⟨by rw [this] at k1Impl; linarith, by simpa using this⟩
  · have hr : ‖ρ‖ < r := by simpa using hr
    rw [min_eq_right hr.le, max_eq_left hr.le] at hvImpl
    have key : ∀ τ : K, ‖ρ‖ < ‖τ‖ → ‖τ‖ < min r (‖ρ‖ * Real.exp ε) →
        x + n * Real.log ‖τ‖ = logLeNatAbs (w g) - primrecSucc (w g) * (Real.log ‖τ‖ - Real.log ‖ρ‖) := fun τ t1 t2 => by
      rw [lt_min_iff] at t2
      have l1 := Real.log_lt_log p0 t1
      have l2Impl := Real.log_lt_log (p0.trans t1) t2.2
      rw [Real.log_mul p0.ne' (Real.exp_ne_zero _), Real.log_exp] at l2Impl
      rw [← (hvImpl τ t1 t2.1).2, hs τ (hvImpl τ t1 t2.1).1 (by simpa using t1) (abs_lt.2 ⟨by linarith, by linarith⟩),
        abs_of_pos (by linarith)]
    obtain ⟨τ, t1, t2⟩ := xLtNorm p _ _ p0 (lt_min hr (lt_mul_of_one_lt_right p0 e1))
    obtain ⟨τ', t3Impl, univPiFinset⟩ := xLtNorm p _ _ p0 t1
    have k1Impl := key τ t1 t2
    have k2Impl := key τ' t3Impl (univPiFinset.trans t2)
    have expLeNorm := Real.log_lt_log (p0.trans t3Impl) univPiFinset
    have : (primrecSucc (w g) : ℝ) = -n := mul_right_cancel₀ (sub_pos.2 expLeNorm).ne' (by linarith)
    exact ⟨by rw [this] at k1Impl; linarith, by rw [if_pos rfl]; exact_mod_cast this⟩
end LogCondition_3

theorem mvPolynomialGtBit (n : ℤ) {x s t : ℝ} (hst : s < t) (h : n ≠ 0 → ∃ u, x + n * u = 0 ∧ (u ≤ s ∨ t ≤ u)) :
    (x + n * s < 0 ∨ (x + n * s = 0 ∧ 0 ≤ -n)) ↔ (x + n * t < 0 ∨ (x + n * t = 0 ∧ 0 ≤ n)) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨u, e, hu⟩ := h hn.ne
    have n0 : (n : ℝ) < 0 := by exact_mod_cast hn
    refine ⟨fun h' => Or.inl (by rcases h' with h' | ⟨h', -⟩ <;> nlinarith), fun h' => ?_⟩
    have h1 := h'.resolve_right fun h => absurd h.2 hn.not_ge
    have h2 : u ≤ s := hu.resolve_right fun h => by nlinarith
    exact (show x + n * s ≤ 0 by nlinarith).lt_or_eq.imp id fun e => ⟨e, by omega⟩
  · simp
  · obtain ⟨u, e, hu⟩ := h hn.ne'
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨fun h' => ?_, fun h' => Or.inl (by rcases h' with h' | ⟨h', -⟩ <;> nlinarith)⟩
    have h1 := h'.resolve_right fun h => absurd h.2 (by omega)
    have h2 : t ≤ u := hu.resolve_left fun h => by nlinarith
    exact (show x + n * t ≤ 0 by nlinarith).lt_or_eq.imp id fun e => ⟨e, hn.le⟩

section IoiCondition_2
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem pNeNatDegree (q : K × ℤ) : ∃ r : K, q.1 ≠ 0 → q.2 ≠ 0 → r ≠ 0 ∧ Real.log ‖q.1‖ + q.2 * Real.log ‖r‖ = 0 := by
  obtain ⟨k, n⟩ := q
  by_cases h : n = 0
  · exact ⟨0, fun _ h' => absurd h h'⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq k (Int.natAbs_pos.2 h)
  have e : Real.log ‖k‖ = (n.natAbs : ℤ) * Real.log ‖r‖ := by rw [← hr, norm_pow, Real.log_pow]; simp
  have tendstoGtAtTop : k ≠ 0 → r ≠ 0 := fun hk h0 => hk (by rw [← hr, h0, zero_pow (Int.natAbs_ne_zero.2 h)])
  rcases Int.natAbs_eq n with h' | h'
  · exact ⟨r⁻¹, fun hk _ => ⟨inv_ne_zero (tendstoGtAtTop hk), by rw [e, ← h', norm_inv, Real.log_inv]; ring⟩⟩
  · refine ⟨r, fun hk _ => ⟨tendstoGtAtTop hk, ?_⟩⟩
    rw [e, show (n.natAbs : ℤ) = -n by omega]; push_cast; ring

theorem finitePlaceEqFinrank {R : Set K} (hR : R.Finite) {y0Impl : ℝ} (h : 0 < y0Impl) : ∃ y > 0, y ≤ y0Impl ∧ ∀ r ∈ R, r ≠ 0 → y ≤ ‖r‖ := by
  induction R, hR using Set.Finite.induction_on with
  | empty => exact ⟨y0Impl, h, le_rfl, by simp⟩
  | @insert r R _ _ ih =>
    obtain ⟨y, h1, h2, h3⟩ := ih
    by_cases tendstoGtAtTop : r = 0
    · exact ⟨y, h1, h2, fun s hs s0 => h3 s (hs.resolve_left (tendstoGtAtTop ▸ s0)) s0⟩
    · exact ⟨min y ‖r‖, lt_min h1 (norm_pos_iff.2 tendstoGtAtTop), (min_le_left _ _).trans h2, fun s hs s0 =>
        hs.elim (fun e => e ▸ min_le_right _ _) fun hs => (min_le_left _ _).trans (h3 s hs s0)⟩

def submoduleInProof_12 {z : F} {c : K} (H : EtaleCoordinates l D z c) (a : K) (g : F) : Prop := ∃ (R : Set K) (S : Set (K × ℤ)), R.Finite ∧
  S.Finite ∧ ∀ x y : ℝ, (∀ r ∈ R, ¬ (x < ‖r‖ ∧ ‖r‖ < y)) → ∃ q ∈ S, q.1 ≠ 0 ∧
    (x = 0 → subalgebraInProof c a → primrecSucc (H.u a g) = q.2) ∧ ∀ τ, IntegralIdentityLogCondition c a τ → x < ‖τ‖ → ‖τ‖ < y →
      logLeNatAbs (H.v a τ g) = Real.log ‖q.1‖ + q.2 * Real.log ‖τ‖

theorem finrankEqSubmodule {z : F} {c : K} (H : EtaleCoordinates l D z c) {a ρ : K} (h : IntegralIdentityLogCondition c a ρ) (g : F) (hg : g ≠ 0) : submoduleInProof_12 H a g := by
  have m1 : ∀ t : K, t ≠ 0 → submoduleInProof_12 H a (ι t) := fun t ht => ⟨∅, {(t, 0)}, Set.finite_empty, Set.finite_singleton _,
    fun x y _ => ⟨_, rfl, ht, fun _ hi => (H.place a hi).1.2 t, fun τ _ _ _ => by simp [H.norm]⟩⟩
  have prodEqMul : ∀ α : K, submoduleInProof_12 H a (z - ι α) := fun α => by
    refine ⟨{α - a}, {(1, 1), (α - a, 0)}, Set.finite_singleton _, Set.toFinite _, fun x y hr => ?_⟩
    by_cases hx : ‖α - a‖ ≤ max x 0
    · refine ⟨(1, 1), Or.inl rfl, one_ne_zero, fun e hi => ?_, fun τ s t _ => ?_⟩
      · obtain rfl : α = a := by simpa [e, sub_eq_zero] using hx
        exact (H.place α hi).2
      · rw [valuationLtOne_29 H s, if_pos (hx.trans (max_le t.le (norm_nonneg _))), H.norm]; simp
    · rw [not_le, max_lt_iff] at hx
      have h0 := norm_pos_iff.1 hx.2
      refine ⟨(α - a, 0), Or.inr rfl, h0, fun _ hi => ?_, fun τ s _ t => ?_⟩
      · rw [(algebraMapNePrimrecSucc H.tosubmoduleInProof_22 hi α).2, if_neg (sub_ne_zero.1 h0)]
      · rw [valuationLtOne_29 H s, if_neg fun h' => hr _ rfl ⟨hx.1, h'.trans_lt t⟩, H.norm]; simp
  have modelInProof : ∀ x y, x ≠ 0 → y ≠ 0 → submoduleInProof_12 H a x → submoduleInProof_12 H a y → submoduleInProof_12 H a (x * y) := by
    rintro f g pairIdentity g0Impl ⟨R, S, r1, s1, h1⟩ ⟨R', S', r2, s2, h2⟩
    refine ⟨R ∪ R', Set.image2 (fun q q' => (q.1 * q'.1, q.2 + q'.2)) S S', r1.union r2, s1.image2 _ s2,
      fun x y hr => ?_⟩
    obtain ⟨q, a1, a2, a3, a4Impl⟩ := h1 x y fun r h => hr r (Or.inl h)
    obtain ⟨q', b1Impl, b2Impl, b3Impl, b4Impl⟩ := h2 x y fun r h => hr r (Or.inr h)
    refine ⟨_, Set.mem_image2_of_mem a1 b1Impl, mul_ne_zero a2 b2Impl, fun e hi => ?_, fun τ s t t' => ?_⟩
    · rw [map_mul, (mulEqPrimrecSucc (valueNeZero_175 _ pairIdentity) (valueNeZero_175 _ g0Impl)).2, a3 e hi, b3Impl e hi]
    · rw [map_mul, (mulEqPrimrecSucc (valueNeZero_175 _ pairIdentity) (valueNeZero_175 _ g0Impl)).1, a4Impl τ s t t', b4Impl τ s t t', norm_mul,
        Real.log_mul (norm_ne_zero_iff.2 a2) (norm_ne_zero_iff.2 b2Impl)]
      push_cast; ring
  have sizeInProof : ∀ x, x ≠ 0 → submoduleInProof_12 H a x → submoduleInProof_12 H a x⁻¹ := by
    rintro f pairIdentity ⟨R, S, r1, s1, h1⟩
    refine ⟨R, (fun q => (q.1⁻¹, -q.2)) '' S, r1, s1.image _, fun x y hr => ?_⟩
    obtain ⟨q, a1, a2, a3, a4Impl⟩ := h1 x y hr
    refine ⟨_, Set.mem_image_of_mem _ a1, inv_ne_zero a2, fun e hi => ?_, fun τ s t t' => ?_⟩
    · rw [(mulBoundInvNeZeroEq _ pairIdentity).2, a3 e hi]
    · rw [(mulBoundInvNeZeroEq _ pairIdentity).1, a4Impl τ s t t', norm_inv, Real.log_inv]
      push_cast; ring
  have ms : ∀ s : Multiset K, (s.map fun α => z - ι α).prod ≠ 0 ∧ submoduleInProof_12 H a (s.map fun α => z - ι α).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using m1 1 one_ne_zero
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨mul_ne_zero (algebraMapDistinct_4 H h α) ih.1, modelInProof _ _ (algebraMapDistinct_4 H h α) ih.1 (prodEqMul α) ih.2⟩
  have mp : ∀ P : Polynomial K, Polynomial.aeval z P ≠ 0 → submoduleInProof_12 H a (Polynomial.aeval z P) := fun P hP => by
    have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun e => hP (by simp [e])
    rw [polynomialEqAlgebraMap_2]
    exact modelInProof _ _ (by simpa using hl) (ms _).1 (m1 _ hl) (ms _).2
  obtain ⟨P, Q, h1, h2⟩ := H.split g hg
  have hx : g * Polynomial.aeval z Q / Polynomial.aeval z P ≠ 0 := fun e => by
    have := h1 a ρ h
    simp [e] at this
  have hP : Polynomial.aeval z P ≠ 0 := fun e => hx (by simp [e])
  have hQ : Polynomial.aeval z Q ≠ 0 := fun e => hx (by simp [e])
  have maxLeMaxRightMap : submoduleInProof_12 H a (g * Polynomial.aeval z Q / Polynomial.aeval z P) := by
    refine ⟨∅, {(1, 0)}, Set.finite_empty, Set.finite_singleton _, fun x y _ =>
      ⟨_, rfl, one_ne_zero, fun _ hi => ?_, fun τ s _ _ => by rw [oneIdentity_102 _ (h1 a τ s), primrecSuccIdentity_8.1]; simp⟩⟩
    obtain ⟨t, ht, hu⟩ := h2 a hi
    have t0 : 1 + t ≠ 0 := fun e => by
      rw [eq_neg_of_add_eq_zero_right e] at ht; simp at ht
    have e1 := algebraMapEqOne_66 (H.place a hi).1 t0
    rw [sub_sub, ← map_one ι, ← map_add, ← e1] at hu
    rw [Valuation.map_eq_of_sub_lt _ hu, e1, primrecSuccIdentity_8.2]
  have := modelInProof _ _ (mul_ne_zero hx hP) (inv_ne_zero hQ) (modelInProof _ _ hx hP maxLeMaxRightMap (mp P hP)) (sizeInProof _ hQ (mp Q hQ))
  rwa [div_mul_cancel₀ _ hP, mul_inv_cancel_right₀ hQ] at this

theorem existsSubalgebra_5 (A : GenIndexLocRedData l D) (j : A.I) (a : K) (T : Set F) (hT : T.Finite) : ∃ R : Set K, R.Finite ∧
    ∀ σ w', SubmoduleMvPolynomialCondition (A.c j) a σ false → NumberFieldCloseLogHeightSetupData A j a σ false w' → (∀ ρ w, SubmoduleMvPolynomialCondition (A.c j) a ρ true → NumberFieldCloseLogHeightSetupData A j a ρ true w →
      ‖ρ‖ < ‖σ‖ → (∀ r ∈ R, ¬ (‖ρ‖ < ‖r‖ ∧ ‖r‖ < ‖σ‖)) → SrcSubMembershipConstSrcData T w w') ∧
    (subalgebraInProof (A.c j) a → (∀ r ∈ R, r ≠ 0 → ‖σ‖ ≤ ‖r‖) → A.PlacePrimrecSuccCondition_2 T (j, a) w') := by
  by_cases ha : subalgebraInProof (A.c j) a ∨ a = 0
  swap
  · exact ⟨∅, Set.finite_empty, fun σ w' d => absurd d.1 ha⟩
  obtain ⟨ackBound_4, q1Impl, q2Impl⟩ := xLtNorm p (max ‖A.c j‖ (1 / 2)) 1 (lt_max_of_lt_right one_half_pos)
    (max_lt (A.H j).thin one_half_lt_one)
  rw [max_lt_iff] at q1Impl
  choose! R S hR hS hP using finrankEqSubmodule (A.H j) (a := a)
    ⟨ha, norm_pos_iff.1 (one_half_pos.trans q1Impl.2), q2Impl, lt_max_of_lt_right q1Impl.1⟩
  choose rtImpl hrtImpl using pNeNatDegree (p := p)
  refine ⟨⋃ g ∈ T \ {0}, R g ∪ rtImpl '' S g, (hT.diff).biUnion fun g hg => (hR g hg.2).union ((hS g hg.2).image _),
    fun σ w' d s => ?_⟩
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 d.2.1
  have s1 : ‖σ‖ ≤ 1 := by have := d.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
  refine ⟨fun ρ w d' s' hlt hr => ?_, fun hi hr => ⟨hi, fun g hg => ?_⟩⟩
  · have tendstoGtAtTop : 0 < ‖ρ‖ := norm_pos_iff.2 d'.2.1
    have instNoIndexOfNat := Real.log_lt_log tendstoGtAtTop hlt
    refine ⟨Real.log ‖σ‖ - Real.log ‖ρ‖, sub_pos.2 instNoIndexOfNat, fun g hg => ?_⟩
    by_cases g0Impl : g = 0
    · simp [g0Impl, primrecSuccIdentity_9.1, primrecSuccIdentity_9.2]
    obtain ⟨q, a1, a2, -, a4Impl⟩ := hP g g0Impl ‖ρ‖ ‖σ‖ fun r h => hr r (Set.mem_biUnion (x := g) ⟨hg, g0Impl⟩ (Or.inl h))
    have hvImpl : ∀ τ : K, ‖ρ‖ < ‖τ‖ → ‖τ‖ < ‖σ‖ → IntegralIdentityLogCondition (A.c j) a τ ∧ logLeNatAbs ((A.H j).v a τ g) =
        Real.log ‖q.1‖ + q.2 * Real.log ‖τ‖ := fun τ t t' =>
      ⟨d'.subIff_2 t (t'.trans_le s1), a4Impl τ (d'.subIff_2 t (t'.trans_le s1)) t t'⟩
    obtain ⟨b1Impl, b2Impl⟩ := s'.subInProof_8 d'.2.1 g0Impl s0 hlt (by rwa [min_eq_right hlt.le, max_eq_left hlt.le])
    obtain ⟨c1, c2⟩ := s.subInProof_8 d.2.1 g0Impl tendstoGtAtTop hlt (by rwa [min_eq_left hlt.le, max_eq_right hlt.le])
    rw [if_pos rfl] at b2Impl
    rw [if_neg Bool.false_ne_true] at c2
    rw [primrecSuccIff_4 (valueNeZero_175 _ g0Impl) one_ne_zero, primrecSuccIff_4 (valueNeZero_175 _ g0Impl) one_ne_zero, b1Impl, b2Impl, c1, c2, primrecSuccIdentity_8.1, primrecSuccIdentity_8.2]
    refine ⟨(neg_neg _).symm, by push_cast; ring, mvPolynomialGtBit _ instNoIndexOfNat fun n0 => ⟨_, (hrtImpl q a2 n0).2, ?_⟩⟩
    have := hr _ (Set.mem_biUnion (x := g) ⟨hg, g0Impl⟩ (Or.inr ⟨q, a1, rfl⟩))
    rw [not_and_or, not_lt, not_lt] at this
    exact this.imp (Real.log_le_log (norm_pos_iff.2 (hrtImpl q a2 n0).1)) (Real.log_le_log s0)
  have pl := ((A.H j).place a hi).1
  by_cases g0Impl : g = 0
  · refine ⟨by simp [g0Impl], by simp [g0Impl], fun t t0 h => ?_⟩
    rw [g0Impl, zero_sub, Valuation.map_neg, algebraMapEqOne_66 pl t0] at h
    exact absurd h (lt_irrefl _)
  have ad : ∀ τ : K, 0 < ‖τ‖ → ‖τ‖ < ‖σ‖ → IntegralIdentityLogCondition (A.c j) a τ := fun τ t t' => ⟨ha, norm_pos_iff.1 t, t'.trans_le s1,
    hi.2.elim (fun e => lt_max_of_lt_right (by simpa [e] using t)) lt_max_of_lt_left⟩
  have fractionRingAlgebraMap : ∀ (f : F) (x : ℝ) (n : ℤ), f ≠ 0 → (∀ τ, IntegralIdentityLogCondition (A.c j) a τ → 0 < ‖τ‖ → ‖τ‖ < ‖σ‖ →
      logLeNatAbs ((A.H j).v a τ f) = x + n * Real.log ‖τ‖) → logLeNatAbs (w' f) = x + n * Real.log ‖σ‖ ∧ primrecSucc (w' f) = n :=
    fun f x n pairIdentity hf => s.subInProof_8 d.2.1 pairIdentity (half_pos s0) (half_lt_self s0) fun τ t t' => by
      rw [max_eq_right (half_lt_self s0).le] at t'
      have t0 := (lt_min (half_pos s0) s0).trans t
      exact ⟨ad τ t0 t', hf τ (ad τ t0 t') t0 t'⟩
  obtain ⟨q, a1, a2, a3, a4Impl⟩ := hP g g0Impl 0 ‖σ‖ fun r h h' => absurd h'.2 (not_lt.2
    (hr r (Set.mem_biUnion (x := g) ⟨hg, g0Impl⟩ (Or.inl h)) (norm_pos_iff.1 h'.1)))
  obtain ⟨c1, c2⟩ := fractionRingAlgebraMap g _ _ g0Impl a4Impl
  refine ⟨c2.trans (a3 rfl hi).symm, fun h => ?_, fun t t0 h => ?_⟩
  · rw [primrecSuccIff_3 (valueNeZero_175 _ g0Impl) (pl.1 g), a3 rfl hi]
    rw [primrecSuccIff_4 (valueNeZero_175 _ g0Impl) one_ne_zero, c1, c2, primrecSuccIdentity_8.1, primrecSuccIdentity_8.2] at h
    refine h.elim (fun h => not_lt.1 fun n0 => ?_) (·.2)
    obtain ⟨e0, e⟩ := hrtImpl q a2 n0.ne
    have := Real.log_le_log s0 (hr _ (Set.mem_biUnion (x := g) ⟨hg, g0Impl⟩ (Or.inr ⟨q, a1, rfl⟩)) e0)
    have n1 : (q.2 : ℝ) < 0 := by exact_mod_cast n0
    nlinarith
  by_cases gt : g = ι t
  · rw [gt]
  have t1 : ι t ≠ 0 := (map_ne_zero _).2 t0
  have e1 := algebraMapEqOne_66 pl t0
  have n0 : q.2 = 0 := by
    rw [← a3 rfl hi, Valuation.map_eq_of_sub_lt _ (e1 ▸ h), e1, primrecSuccIdentity_8.2]
  have pairIdentity : g / ι t - 1 ≠ 0 := sub_ne_zero.2 fun e => gt ((div_eq_one_iff_eq t1).1 e)
  obtain ⟨y, y0Impl, y1Impl, y2⟩ := finitePlaceEqFinrank ((hR _ pairIdentity).union ((hS _ pairIdentity).image rtImpl)) s0
  obtain ⟨q', b1Impl, b2Impl, b3Impl, b4Impl⟩ := hP _ pairIdentity 0 y fun r h h' => absurd h'.2 (not_lt.2
    (y2 r (Or.inl h) (norm_pos_iff.1 h'.1)))
  have n1 : 0 < q'.2 := by
    have hu : (A.H j).u a (g / ι t - 1) < 1 := by rw [div_sub_one t1, map_div₀, e1, div_one]; exact h
    rw [← b3Impl rfl hi]
    exact lt_of_le_of_ne ((primrecSuccIff_3 (valueNeZero_175 _ pairIdentity) (pl.1 _)).1 hu.le) fun e =>
      hu.ne (xEqOne_3 (valueNeZero_175 _ pairIdentity) (pl.1 _) e.symm)
  obtain ⟨τ, t2, t3Impl⟩ := xLtNorm p _ _ (half_pos y0Impl) (half_lt_self y0Impl)
  have univPiFinset := (half_pos y0Impl).trans t2
  have ltOfLeOfNeSubAddCancel := ad τ univPiFinset (t3Impl.trans_le y1Impl)
  obtain ⟨e0, e⟩ := hrtImpl q' b2Impl n1.ne'
  have l1 := Real.log_lt_log univPiFinset (t3Impl.trans_le (y2 _ (Or.inr ⟨q', b1Impl, rfl⟩) e0))
  have n2Impl : (0 : ℝ) < q'.2 := by exact_mod_cast n1
  have v1 : (A.H j).v a τ (g / ι t) = 1 := oneIdentity_102 _ (by
    rw [← map_one ((A.H j).v a τ), eqOrNeMapZeroLt _ pairIdentity one_ne_zero, map_one, primrecSuccIdentity_8.1, b4Impl τ ltOfLeOfNeSubAddCancel univPiFinset t3Impl]; nlinarith)
  rw [map_div₀, div_eq_one_iff_eq (valueNeZero_175 _ t1)] at v1
  have x1 := a4Impl τ ltOfLeOfNeSubAddCancel univPiFinset (t3Impl.trans_le y1Impl)
  rw [v1, (A.H j).norm, n0] at x1
  obtain ⟨d1, d2⟩ := fractionRingAlgebraMap (ι t) (Real.log ‖t‖) 0 t1 fun τ _ _ _ => by simp [(A.H j).norm]
  rw [xEqMultiplicative _ (valueNeZero_175 w' g0Impl), xEqMultiplicative _ (valueNeZero_175 w' t1), c1, c2, d1, d2, n0, x1]
  simp
end IoiCondition_2

end baseSubalgebra

end Arithmetic.PadicValuationGraphs
