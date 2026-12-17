import P.TranscendenceValuations.SmoothHypersurfaceCharts.TrdegAlgebraicClosure
import P.TranscendenceValuations.SmoothHypersurfaceCharts.SubmodulePiecewiseCondition

noncomputable section

open Matrix IntermediateField Set UniformBounds UniformBoundedness.ReductionModP.J

namespace ProjectiveVarieties.K.AddValuationCondition

section ord
variable {E : Type} [Field E] {O : ValuationSubring E} {π : E} {ord : E → ℤ}

def ValuationOrdCondition (O : ValuationSubring E) (π : E) (ord : E → ℤ) : Prop := IooCarrierCondition O π ∧ ∀ a ≠ 0, O.valuation a = O.valuation π ^ ord a

theorem valuationIdentity_157 {π' : E} (h : IooCarrierCondition O π) (h' : IooCarrierCondition O π') : O.valuation π' = O.valuation π :=
  le_antisymm (h.2.2 _ h'.2.1) (h'.2.2 _ h.2.1)

theorem existsOrd (hO : IsDiscreteValuationRing O) (h : IooCarrierCondition O π) : ∃ ord, ValuationOrdCondition O π ord := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have A : ∀ a ∈ O, a ≠ 0 → ∃ n : ℕ, O.valuation a = O.valuation ϖ ^ n := fun a ha a0 => by
    obtain ⟨n, u, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨a, ha⟩ : O))
      (fun e => a0 (congrArg Subtype.val e)) hϖ
    refine ⟨n, ?_⟩
    have e' : a = ((u : O) : E) * (ϖ : E) ^ n := by simpa using congrArg Subtype.val e
    rw [e', map_mul, map_pow, O.valuation_unit, one_mul]
  have l1 : O.valuation ϖ < 1 := (O.valuation_lt_one_iff ϖ).1 hϖ.not_isUnit
  have B : O.valuation ϖ = O.valuation π := by
    refine le_antisymm (h.2.2 _ l1) ?_
    obtain ⟨n, hn⟩ := A π ((O.valuation_le_one_iff _).1 h.2.1.le) h.1
    rw [hn]
    refine pow_le_of_le_one zero_le l1.le ?_
    rintro rfl
    exact h.2.1.ne (by simpa using hn)
  have C : ∀ a : E, ∃ n : ℤ, a ≠ 0 → O.valuation a = O.valuation π ^ n := fun a => by
    by_cases a0 : a = 0
    · exact ⟨0, fun h => absurd a0 h⟩
    rcases O.mem_or_inv_mem a with m | m
    · obtain ⟨n, hn⟩ := A a m a0
      exact ⟨n, fun _ => by rw [hn, B, zpow_natCast]⟩
    · obtain ⟨n, hn⟩ := A _ m (inv_ne_zero a0)
      exact ⟨-n, fun _ => by rw [_root_.zpow_neg, zpow_natCast, ← B, ← hn, map_inv₀, inv_inv]⟩
  choose ord hordImpl using C
  exact ⟨ord, h, hordImpl⟩

theorem ValuationOrdCondition.aIdentity (h : ValuationOrdCondition O π ord) : 0 < O.valuation π := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h.1.1)

theorem ValuationOrdCondition.valuationIffComap (h : ValuationOrdCondition O π ord) {a b : E} (a0 : a ≠ 0) (b0Impl : b ≠ 0) : O.valuation a ≤ O.valuation b ↔ ord b ≤ ord a := by
  rw [h.2 a a0, h.2 b b0Impl, zpow_le_zpow_iff_right_of_lt_one₀ h.aIdentity h.1.2.1]

theorem ValuationOrdCondition.eq (h : ValuationOrdCondition O π ord) {a : E} (a0 : a ≠ 0) {n : ℤ} (e : O.valuation a = O.valuation π ^ n) : ord a = n :=
  zpow_right_injective₀ h.aIdentity h.1.2.1.ne ((h.2 a a0).symm.trans e)

theorem ValuationOrdCondition.mul (h : ValuationOrdCondition O π ord) {a b : E} (a0 : a ≠ 0) (b0Impl : b ≠ 0) : ord (a * b) = ord a + ord b :=
  h.eq (mul_ne_zero a0 b0Impl) (by rw [map_mul, h.2 a a0, h.2 b b0Impl, zpow_add₀ h.aIdentity.ne'])

theorem ValuationOrdCondition.fderivIdentity (h : ValuationOrdCondition O π ord) {a : E} (a0 : a ≠ 0) : ord a⁻¹ = -ord a :=
  h.eq (inv_ne_zero a0) (by rw [map_inv₀, h.2 a a0, _root_.zpow_neg])

theorem ValuationOrdCondition.pow (h : ValuationOrdCondition O π ord) {a : E} (a0 : a ≠ 0) (n : ℕ) : ord (a ^ n) = n * ord a :=
  h.eq (pow_ne_zero _ a0) (by rw [map_pow, h.2 a a0, ← zpow_natCast, ← _root_.zpow_mul, mul_comm])

theorem ValuationOrdCondition.aevalIff (h : ValuationOrdCondition O π ord) {a : E} (e : O.valuation a = 1) : ord a = 0 :=
  h.eq (by rintro rfl; simp at e) (by rw [e, zpow_zero])

theorem ValuationOrdCondition.valuationIdentity_2 (h : ValuationOrdCondition O π ord) {π' : E} (h' : IooCarrierCondition O π') : ord π' = 1 :=
  h.eq h'.1 (by rw [valuationIdentity_157 h.1 h', zpow_one])

theorem valuationEqOne {a : E} (a0 : a ≠ 0) (m : a ∈ O) (m' : a⁻¹ ∈ O) : O.valuation a = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 m) ?_
  have := (O.valuation_le_one_iff _).2 m'
  rwa [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 a0))] at this

theorem logBound_2 {l : ℕ} (x : Fin l → E) (O : ValuationSubring E) (j : Fin (l + 1)) : O.valuation (SmoothHypersurfaces.ackMembership x j) ≤ ht x O := by
  refine Fin.cases ?_ (fun j => ?_) j
  · exact (map_one _).trans_le (le_max_left _ _)
  · exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ j))

theorem valuationIdentity_48 {l : ℕ} (x : Fin l → E) (O : ValuationSubring E) : ∃ j, O.valuation (SmoothHypersurfaces.ackMembership x j) = ht x O := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => O.valuation (SmoothHypersurfaces.ackMembership x j)) Finset.univ_nonempty
  refine ⟨j, le_antisymm (logBound_2 x O j) (max_le ?_ (Finset.sup_le fun i _ => hj i.succ (Finset.mem_univ _)))⟩
  exact (map_one _).symm.trans_le (hj 0 (Finset.mem_univ _))

theorem homogeneousComponentNeZero {l : ℕ} {x : Fin l → E} {a : E} (h : O.valuation a = ht x O) : a ≠ 0 := by
  rintro rfl
  have : 1 ≤ ht x O := le_max_left _ _
  rw [← h] at this
  simp at this

variable {L : Type} [Field L] [Algebra E L] {v : AbsoluteValue L ℝ} {w : ℝ}

theorem ValuationOrdCondition.valuationBound_8 (h : ValuationOrdCondition O π ord) (hπ : v (algebraMap E L π) = Real.exp (-w))
    (hvImpl : ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b) {a : E} (a0 : a ≠ 0) :
    Real.log (v (algebraMap E L a)) = -(w * ord a) := by
  have e : O.valuation a = O.valuation (π ^ ord a) := by rw [map_zpow₀, h.2 a a0]
  rw [le_antisymm ((hvImpl _ _).2 e.le) ((hvImpl _ _).2 e.ge), map_zpow₀, map_zpow₀, hπ, Real.log_zpow, Real.log_exp]
  ring

theorem algebraMapIdentity_275 {l : ℕ} {x : Fin l → E} {j : Fin (l + 1)} (h : O.valuation (SmoothHypersurfaces.ackMembership x j) = ht x O)
    (hvImpl : ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b) :
    ⨆ i, v (algebraMap E L (SmoothHypersurfaces.ackMembership x i)) = v (algebraMap E L (SmoothHypersurfaces.ackMembership x j)) :=
  le_antisymm (ciSup_le fun i => (hvImpl _ _).2 ((logBound_2 x O i).trans h.ge))
    (le_ciSup (f := fun i => v (algebraMap E L (SmoothHypersurfaces.ackMembership x i))) (Finite.bddAbove_range _) j)

end ord

theorem sumIdentity_5 {P : Type} (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) (γ : P →₀ ℚ) :
    ∑ᶠ p : {p // 0 < w p}, w p.1 * γ p.1 = γ.sum fun p a => w p * a := by
  rw [finsum_subtype_eq_finsum_cond (f := fun p => w p * (γ p : ℝ)) (p := fun p => 0 < w p), Finsupp.sum, ← finsum_eq_sum_of_support_subset]
  · refine finsum_congr fun p => ?_
    by_cases h : 0 < w p
    · simp [h]
    · have : w p = 0 := le_antisymm (not_lt.1 h) (hw p)
      simp [this]
  · intro p hp
    have : (γ p : ℝ) ≠ 0 := right_ne_zero_of_mul hp
    simpa using this

theorem lamBound_12 (a : ℤ) (N μ : ℕ) (h : (a : ℚ) ≤ N * (1 - 1 / μ)) : a ≤ (N - N ⌈/⌉ μ : ℕ) := by
  rcases Nat.eq_zero_or_pos μ with rfl | hμ
  · have h' : (a : ℚ) ≤ ((N : ℤ) : ℚ) := by simpa using h
    have : a ≤ N := by exact_mod_cast h'
    simpa using this
  rcases le_total a 0 with a0 | a0
  · exact a0.trans (Int.natCast_nonneg _)
  lift a to ℕ using a0
  have m0 : (0 : ℚ) < μ := by exact_mod_cast hμ
  have h1 : (a : ℚ) * μ + N ≤ N * μ := by
    have h2 := mul_le_mul_of_nonneg_right h m0.le
    have e : (N : ℚ) * (1 - 1 / μ) * μ = N * μ - N := by field_simp
    rw [e] at h2
    push_cast at h2
    linarith
  have h2 : a * μ + N ≤ N * μ := by exact_mod_cast h1
  have h3 : a ≤ N := Nat.le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) h2) hμ
  have h4 : N ⌈/⌉ μ ≤ N - a := by
    rw [ceilDiv_le_iff_le_mul hμ, Nat.mul_sub, mul_comm μ N, mul_comm μ a]
    omega
  have : a ≤ N - N ⌈/⌉ μ := by omega
  exact_mod_cast this

theorem aNeLog_2 {a w : ℝ} (μ : ℕ) (h : a ^ max μ 1 = Real.exp (-w) ^ (max μ 1 - max μ 1 ⌈/⌉ μ)) :
    a ≠ 0 ∧ Real.log a = -(w * (1 - 1 / μ)) := by
  constructor
  · rintro rfl
    rw [zero_pow (by omega)] at h
    exact (pow_pos (Real.exp_pos _) _).ne h
  have h' := congrArg Real.log h
  rw [Real.log_pow, Real.log_pow, Real.log_exp] at h'
  rcases Nat.eq_zero_or_pos μ with rfl | hμ
  · simpa using h'
  have e : μ ⌈/⌉ μ = 1 := by simpa using smul_ceilDiv hμ (1 : ℕ)
  rw [max_eq_left hμ, e, Nat.cast_sub hμ] at h'
  have m0 : (μ : ℝ) ≠ 0 := by exact_mod_cast hμ.ne'
  field_simp
  push_cast at h'
  linarith

section frames
variable {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] {n l : ℕ} {z : Fin n → E} {D : Fin n → Derivation k E E}
  {O : ValuationSubring E}

omit [CharZero k] in
theorem valuationLeOne_18 (a : subringInProof_4 z D) : evalInProof D z = 1 := by
  have : (of fun a b => D a (z b)) = (1 : Matrix (Fin n) (Fin n) E) := by
    ext i j; rw [of_apply, a.dual, one_apply]
  rw [evalInProof, this, det_one]

theorem valuationBound_141 (uniformBounds : UpdateSubringCondition) (uniformBounds_2 : RelativeInequalityAtCardCondition) (a : subringInProof_4 z D) {u : Fin n → E} {i : Fin n} (d : IsTranscendenceBasisValuation k O u i) (h : IooCarrierCondition O (u i)) {u' : Fin n → E}
    (m : ∀ j, u' j ∈ O) : O.valuation (evalInProof D u') ≤ O.valuation (evalInProof D u) := by
  simpa using ((uniformBounds_2 k E a.fg _ z D a O (uniformBounds k E a.fg _ O u i d).1).2.1 u i 1 (evalInProof D u') 1 d h).1 ⟨u', m, by simp⟩

omit [CharZero k] in
theorem factorialBound {μ : ValuationSubring E → ℕ} {x : Fin l → E} {M : ℕ} {g : E} (h : ∀ j, subalgebraInProof_8 D μ M (fun _ => 1) (g * SmoothHypersurfaces.ackMembership x j)) :
    subalgebraInProof_8 D μ M (fun O => (ht x O)⁻¹) g := fun O d π hπ => by
  obtain ⟨j, hj⟩ := valuationIdentity_48 x O
  obtain ⟨u, hu, le⟩ := h j O d π hπ
  refine ⟨u, hu, ?_⟩
  rw [mul_right_comm, map_mul, hj, one_mul] at le
  have p : 0 < ht x O := zero_lt_one.trans_le (le_max_left _ _)
  show _ ≤ (ht x O)⁻¹ * _
  rw [← div_eq_inv_mul, le_div_iff₀ p]
  exact le

theorem detNeLog (vEqZero : MatrixIsHomogeneousCondition) (uniformBounds : UpdateSubringCondition) (uniformBounds_2 : RelativeInequalityAtCardCondition) (a : subringInProof_4 z D) {u : Fin n → E} {i : Fin n} (d : IsTranscendenceBasisValuation k O u i) {ord : E → ℤ}
    (h : ValuationOrdCondition O (u i) ord) {L : Type} [Field L] [Algebra E L] {v : AbsoluteValue L ℝ} {w : ℝ}
    (hπ : v (algebraMap E L (u i)) = Real.exp (-w))
    (hvImpl : ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b) {u' : Fin n → E} {i' : Fin n}
    {D' : Fin n → Derivation k E E} {s : L} (d' : IsTranscendenceBasisValuation k O u' i') (h' : IooCarrierCondition O (u' i')) (a' : subringInProof_4 u' D') {A : Matrix (Fin n) (Fin n) L}
    (hA : ∀ j b, A j b = (if j = i' then s else 1) * algebraMap E L (D' j (z b))) {μ : ℕ}
    (hs : v s ^ max μ 1 = v (algebraMap E L (u' i')) ^ (max μ 1 - max μ 1 ⌈/⌉ μ)) :
    A.det ≠ 0 ∧ Real.log (v A.det) = -(w * (-ord (evalInProof D u) + (1 - 1 / μ))) := by
  have e := valuationIdentity_157 h.1 h'
  rw [le_antisymm ((hvImpl _ _).2 e.le) ((hvImpl _ _).2 e.ge), hπ] at hs
  obtain ⟨s0, leCiSupBddAboveRangeLe⟩ := aNeLog_2 μ hs
  have eA : A = diagonal (fun j => if j = i' then s else 1) * (algebraMap E L).mapMatrix (of fun j b => D' j (z b)) := by
    ext j b; rw [diagonal_mul, hA]; rfl
  have eD : A.det = s * algebraMap E L (evalInProof D' z) := by
    rw [eA, det_mul, det_diagonal, ← RingHom.map_det, Finset.prod_ite_eq']
    simp [evalInProof]
  obtain ⟨n1, c1⟩ := (vEqZero k E a.fg _ u' d'.1).2 z D a
  have n2Impl := ((vEqZero k E a.fg _ u d.1).2 z D a).1
  have e2 : evalInProof D' z = (evalInProof D u')⁻¹ := eq_inv_of_mul_eq_one_right ((c1 D' a' z).symm.trans (valuationLeOne_18 a))
  have e3Impl : ord (evalInProof D u') = ord (evalInProof D u) := le_antisymm
    ((h.valuationIffComap n2Impl n1).1 (valuationBound_141 uniformBounds uniformBounds_2 a d' h' (uniformBounds k E a.fg _ O u i d).2.1))
    ((h.valuationIffComap n1 n2Impl).1 (valuationBound_141 uniformBounds uniformBounds_2 a d h.1 (uniformBounds k E a.fg _ O u' i' d').2.1))
  have toNNRealSubmodule : algebraMap E L (evalInProof D' z) ≠ 0 := by rw [e2]; simpa using n1
  refine ⟨by rw [eD]; exact mul_ne_zero (v.ne_zero_iff.1 s0) toNNRealSubmodule, ?_⟩
  rw [eD, map_mul, Real.log_mul s0 (v.ne_zero_iff.2 toNNRealSubmodule), leCiSupBddAboveRangeLe, e2, h.valuationBound_8 hπ hvImpl (inv_ne_zero n1), h.fderivIdentity n1, e3Impl]
  push_cast
  ring

theorem valuationLePow_3 (vEqZero : MatrixIsHomogeneousCondition) (uniformBounds : UpdateSubringCondition) (uniformBounds_2 : RelativeInequalityAtCardCondition) (subMembership : SubringSubCondition) (a : subringInProof_4 z D) {P : Type} (O : P → ValuationSubring E) (u : P → Fin n → E)
    (i : P → Fin n) (hd : ∀ p, IsTranscendenceBasisValuation k (O p) (u p) (i p) ∧ IooCarrierCondition (O p) (u p (i p))) (hf : ∀ f, {p | f ∉ O p}.Finite)
    (hk : {p | ¬ ∀ j, DifferentiableOnIccCondition (D j) (O p) univ}.Finite) (ν : P → ℕ) (hν : {p | ν p ≠ 1}.Finite) (x : Fin l → E)
    (al : Algebra.IsAlgebraic (adjoin k (range x)) E) :
    ∃ (ord : P → E → ℤ) (t : P → Fin (l + 1)) (Γ : AddSubgroup (P →₀ ℚ)) (H K : P →₀ ℚ), (∀ p, ValuationOrdCondition (O p) (u p (i p)) (ord p)) ∧
      (∀ p, (O p).valuation (SmoothHypersurfaces.ackMembership x (t p)) = ht x (O p)) ∧ (∀ f ≠ 0, ∃ γ ∈ Γ, ∀ p, γ p = ord p f) ∧
      (∀ p, H p = -ord p (SmoothHypersurfaces.ackMembership x (t p))) ∧ (∀ p, K p = -ord p (evalInProof D (u p)) + (1 - 1 / ν p)) ∧ 0 ≤ H ∧
      (∀ p, ∃ γ ∈ Γ, ∃ c : ℕ, Finsupp.single p 1 ≤ γ + c • H) ∧ ∀ N : ℕ, ∀ γ ∈ Γ, H ≤ γ + N • K → ∃ g ≠ 0, ∀ j p π, IooCarrierCondition (O p) π →
        BoundedByJacobianPower D (O p) N (g * SmoothHypersurfaces.ackMembership x j * π ^ (N - N ⌈/⌉ ν p)) 1 := by
  classical
  have natDegreeBound := fun p => uniformBounds k E a.fg _ (O p) (u p) (i p) (hd p).1
  choose ord ho using fun p => existsOrd (natDegreeBound p).1.1 (hd p).2
  choose t ht' using fun p => valuationIdentity_48 x (O p)
  have fa : ∀ {m : ℕ} (y : Fin m → E), {p | ¬ ∀ j, y j ∈ O p}.Finite := fun y =>
    (finite_iUnion fun j => hf (y j)).subset fun p hp => by simpa using hp
  have elimBound_2 := fun p => ((vEqZero k E a.fg _ (u p) (hd p).1.1).2 z D a).1
  let Γ : AddSubgroup (P →₀ ℚ) :=
    { carrier := {γ | ∃ f ≠ 0, ∀ p, γ p = ord p f}
      zero_mem' := ⟨1, one_ne_zero, fun p => by rw [(ho p).aevalIff (map_one _)]; rfl⟩
      add_mem' := by
        rintro γ γ' ⟨f, pairIdentity, h⟩ ⟨f', hValueEqZero_32, h'⟩
        exact ⟨f * f', mul_ne_zero pairIdentity hValueEqZero_32, fun p => by rw [(ho p).mul pairIdentity hValueEqZero_32, Finsupp.add_apply, h, h', Int.cast_add]⟩
      neg_mem' := by
        rintro γ ⟨f, pairIdentity, h⟩
        exact ⟨f⁻¹, inv_ne_zero pairIdentity, fun p => by rw [(ho p).fderivIdentity pairIdentity, Finsupp.neg_apply, h, Int.cast_neg]⟩ }
  have hΓ : ∀ f ≠ 0, ∃ γ ∈ Γ, ∀ p, γ p = ord p f := fun f pairIdentity => by
    have fs : (Function.support fun p => (ord p f : ℚ)).Finite := ((hf f).union (hf f⁻¹)).subset fun p hp => by
      by_contra hn
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
      exact hp (by simp [(ho p).aevalIff (valuationEqOne pairIdentity hn.1 hn.2)])
    exact ⟨.ofSupportFinite _ fs, ⟨f, pairIdentity, fun _ => rfl⟩, fun _ => rfl⟩
  have frameIsForm : (Function.support fun p => (-ord p (SmoothHypersurfaces.ackMembership x (t p)) : ℚ)).Finite := (fa x).subset fun p hp hn => hp (by
    have : ht x (O p) = 1 := max_eq_left (Finset.sup_le fun j _ => ((O p).valuation_le_one_iff _).2 (hn j))
    simp [(ho p).aevalIff ((ht' p).trans this)])
  have submoduleZMod_8 : (Function.support fun p => (-ord p (evalInProof D (u p)) + (1 - 1 / ν p) : ℚ)).Finite :=
    (((fa z).union hk).union hν).subset fun p hp => by
      by_contra hn
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
      have e : (O p).valuation (evalInProof D (u p)) = 1 := by
        refine le_antisymm (evalBoundInProof_6 _ fun τ => Finset.prod_le_one fun b _ => ?_) ?_
        · exact ((O p).valuation_le_one_iff _).2 (hn.1.2 _ _ (mem_univ _) ((natDegreeBound p).2.1 b))
        · simpa [valuationLeOne_18 a] using valuationBound_141 uniformBounds uniformBounds_2 a (hd p).1 (hd p).2 hn.1.1
      exact hp (by simp [(ho p).aevalIff e, hn.2])
  have matrixInProof_26 := fun p => homogeneousComponentNeZero (ht' p)
  refine ⟨ord, t, Γ, .ofSupportFinite _ frameIsForm, .ofSupportFinite _ submoduleZMod_8, ho, ht', hΓ, fun _ => rfl, fun _ => rfl, fun p => ?_,
    fun p => ?_, ?_⟩
  · have := ((ho p).valuationIffComap one_ne_zero (matrixInProof_26 p)).1 ((logBound_2 x (O p) 0).trans (ht' p).ge)
    rw [(ho p).aevalIff (map_one _)] at this
    show (0 : ℚ) ≤ -ord p (SmoothHypersurfaces.ackMembership x (t p))
    exact_mod_cast neg_nonneg.2 this
  · obtain ⟨d, d0, c, h⟩ := subMembership k E (Fin l) (Fin 1) x (fun _ => (u p (i p))⁻¹) fun _ => al.isAlgebraic _
    obtain ⟨γ, m, hγ⟩ := hΓ d d0
    refine ⟨γ, m, c, fun q => ?_⟩
    have key : ∀ j, SmoothHypersurfaces.ackMembership (fun _ : Fin 1 => (u p (i p))⁻¹) j ≠ 0 →
        c * ord q (SmoothHypersurfaces.ackMembership x (t q)) ≤ ord q d + ord q (SmoothHypersurfaces.ackMembership (fun _ : Fin 1 => (u p (i p))⁻¹) j) := fun j j0Impl => by
      rw [← (ho q).mul d0 j0Impl, ← (ho q).pow (matrixInProof_26 q), ← (ho q).valuationIffComap (mul_ne_zero d0 j0Impl) (pow_ne_zero _ (matrixInProof_26 q)), map_mul, map_pow, ht']
      exact le_trans (by gcongr; exact logBound_2 _ _ j) (h (O q) (natDegreeBound q).1.2)
    show Finsupp.single p 1 q ≤ γ q + c • (-ord q (SmoothHypersurfaces.ackMembership x (t q)) : ℚ)
    rw [hγ, nsmul_eq_mul]
    by_cases e : p = q
    · subst e
      have h1 : c * ord p (SmoothHypersurfaces.ackMembership x (t p)) ≤ ord p d + ord p (u p (i p))⁻¹ := key (Fin.succ 0) (inv_ne_zero (hd p).2.1)
      rw [(ho p).fderivIdentity (hd p).2.1, (ho p).valuationIdentity_2 (hd p).2] at h1
      have h2 : ((c * ord p (SmoothHypersurfaces.ackMembership x (t p)) : ℤ) : ℚ) ≤ (ord p d + -1 : ℤ) := by exact_mod_cast h1
      push_cast at h2
      rw [Finsupp.single_eq_same]
      linarith
    · have h1 : c * ord q (SmoothHypersurfaces.ackMembership x (t q)) ≤ ord q d + ord q 1 := key 0 one_ne_zero
      rw [(ho q).aevalIff (map_one _), add_zero] at h1
      have h2 : ((c * ord q (SmoothHypersurfaces.ackMembership x (t q)) : ℤ) : ℚ) ≤ (ord q d : ℤ) := by exact_mod_cast h1
      push_cast at h2
      rw [Finsupp.single_apply, ite_eq_right e]
      linarith
  · rintro N γ ⟨g, g0Impl, hg⟩ le
    refine ⟨g, g0Impl, fun j p π hπ => ⟨u p, (natDegreeBound p).2.1, ?_⟩⟩
    have h1 : (-ord p (SmoothHypersurfaces.ackMembership x (t p)) : ℚ) ≤ γ p + N • (-ord p (evalInProof D (u p)) + (1 - 1 / ν p) : ℚ) := le p
    rw [hg, nsmul_eq_mul] at h1
    have h2 := lamBound_12 (N * ord p (evalInProof D (u p)) - ord p g - ord p (SmoothHypersurfaces.ackMembership x (t p))) N (ν p) (by push_cast; linarith)
    have h3 : (O p).valuation (g * SmoothHypersurfaces.ackMembership x (t p) * π ^ (N - N ⌈/⌉ ν p)) ≤ (O p).valuation (evalInProof D (u p) ^ N) := by
      rw [(ho p).valuationIffComap (mul_ne_zero (mul_ne_zero g0Impl (matrixInProof_26 p)) (pow_ne_zero _ hπ.1)) (pow_ne_zero _ (elimBound_2 p)),
        (ho p).mul (mul_ne_zero g0Impl (matrixInProof_26 p)) (pow_ne_zero _ hπ.1), (ho p).mul g0Impl (matrixInProof_26 p), (ho p).pow hπ.1, (ho p).pow (elimBound_2 p), (ho p).valuationIdentity_2 hπ]
      linarith
    rw [one_mul, ← map_pow]
    refine le_trans ?_ h3
    simp only [map_mul]
    gcongr
    exact (logBound_2 x _ j).trans (ht' p).ge

end frames

end ProjectiveVarieties.K.AddValuationCondition
