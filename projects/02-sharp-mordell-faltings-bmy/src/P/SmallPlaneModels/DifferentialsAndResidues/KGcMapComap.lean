module
public import P.NumberFieldHouses.PlaneModels.SingleNonnegWithZero

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace AlgebraicFunctionFields.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [submoduleInProof_4 k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [submoduleInProof_4 k'' G]

omit [submoduleInProof_4 k F] [submoduleInProof_4 k' E] in
theorem transcendentalInProof_54 (m : EncPrimrecCondition k F k' E) {t : F} (h : Transcendental k t) : Transcendental k' (m.φ t) :=
  transcendentalIffRange.2 fun ⟨a, ha⟩ => transcendentalIffRange.1 h ⟨m.σ.symm a, m.φ.injective (by rw [m.comm, m.σ.apply_symm_apply, ha])⟩

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem tNeZero {t : F} (h : Transcendental k t) : t ≠ 0 := fun z => h (z ▸ isAlgebraic_zero)

omit [IsAlgClosed k] [submoduleInProof_4 k F] [IsAlgClosed k'] [submoduleInProof_4 k' E] in
theorem toSubfieldIdentity (m : EncPrimrecCondition k F k' E) (t : F) : k'⟮m.φ t⟯.toSubfield = k⟮t⟯.toSubfield.map m.φ := by
  rw [adjoin_toSubfield, adjoin_toSubfield, RingHom.map_field_closure, Set.image_union,
    Set.image_singleton, ← Set.range_comp, show m.φ ∘ algebraMap k F = algebraMap k' E ∘ m.σ from
      funext m.comm, m.σ.surjective.range_comp]

omit [IsAlgClosed k] [submoduleInProof_4 k F] [IsAlgClosed k'] [submoduleInProof_4 k' E] in
theorem finrankIdentity_56 (m : EncPrimrecCondition k F k' E) (A : Subfield F) : finrank (A.map m.φ) E = finrank A F * m.asIdealEqP := by
  rw [EncPrimrecCondition.asIdealEqP, m.φ.fieldRange_eq_map, ← Subfield.relfinrank_mul_finrank_top ((Subfield.gc_map_comap m.φ).monotone_l le_top),
    Subfield.relfinrank_map_map, Subfield.relfinrank_top_right]

theorem overFinrankBound (m : EncPrimrecCondition k F k' E) (Q : valuationSubringInProof k' E) : m.Over Q (m.finrankBound Q) := by
  obtain ⟨t, ht, -⟩ := submoduleInProof_4.ex (k := k) (F := F)
  obtain ⟨P, hP⟩ := coeffIdentity_11 (k := k) (Q.1.valuationSubring.comap m.φ) (fun z => by
    have w : ∀ f, Q.1 (m.φ f) ≤ 1 := fun f => z.ge (ValuationSubring.mem_top f)
    have a := Q.specMapIdentity (w t)
    have b := w (t - algebraMap k F (m.σ.symm (Q.ev (m.φ t))))⁻¹
    rw [map_inv₀, map_sub, m.comm, m.σ.apply_symm_apply, map_inv₀, inv_le_one₀ (Q.1.pos_iff.2
      fun e => transcendentalIffRange.1 (transcendentalInProof_54 m ht) ⟨_, (sub_eq_zero.1 e).symm⟩)] at b
    exact a.not_ge b) fun a => (Q.vAddIffValuation _).1 (by rw [m.comm, Q.algebraMapEqZero])
  exact Classical.epsilon_spec (p := m.Over Q) ⟨P, hP⟩

theorem transcendentalIff_4 (P : valuationSubringInProof k F) : ∃ t : F, Transcendental k t ∧ ∀ R : valuationSubringInProof k F, 0 < R.valuationIdentity t ↔ R = P := by
  obtain ⟨t, ht, -⟩ := submoduleInProof_4.ex (k := k) (F := F)
  obtain ⟨n, a, b, ha, hb, -, rfl⟩ := aevalDistinct_4 P t
  obtain ⟨s, s1, s2⟩ : ∃ s ∈ pImpl (n • mvPolynomialEqAeval P), Transcendental k s := by
    by_contra! c
    exact ht ((div_eq_mul_inv a b).symm ▸ (not_not.1 (c a ha)).mul (not_not.1 (c b hb)).inv)
  have i : Transcendental k s⁻¹ := fun h => s2 (IsAlgebraic.inv_iff.1 h)
  have k : ∀ R : valuationSubringInProof k F, 0 < R.valuationIdentity s⁻¹ → R = P := fun R h => by
    by_contra c
    have := (valuationIdentityIff_3 (tNeZero s2)).1 s1 R
    rw [← zpow_neg_one, R.valuationIdentityIdentity] at h
    simp [Ne.symm c] at this
    omega
  refine ⟨_, i, fun R => ⟨k R, fun e => ?_⟩⟩
  obtain ⟨R', h⟩ := existsHeightOneSpectrumAsIdeal i 0
  rw [map_zero, sub_zero, ← R'.valuationIdentityPos (tNeZero i)] at h
  rwa [e, ← k R' h]

theorem EncPrimrecCondition.adjoinIntegralClosure (m : EncPrimrecCondition k F k' E) : FiniteDimensional m.φ.fieldRange E := by
  obtain ⟨t, ht, -⟩ := submoduleInProof_4.ex (k := k) (F := F)
  have := finiteDimensionalInProof (transcendentalInProof_54 m ht)
  have h : k'⟮m.φ t⟯.toSubfield ≤ m.φ.fieldRange := by
    rw [toSubfieldIdentity, m.φ.fieldRange_eq_map]
    exact (Subfield.gc_map_comap m.φ).monotone_l le_top
  let _ : Algebra k'⟮m.φ t⟯ m.φ.fieldRange := (Subfield.inclusion h).toAlgebra
  have : IsScalarTower k'⟮m.φ t⟯ m.φ.fieldRange E := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k'⟮m.φ t⟯ _ _

theorem EncPrimrecCondition.finrankBound_5 (m : EncPrimrecCondition k F k' E) : 0 < m.asIdealEqP := have := m.adjoinIntegralClosure; finrank_pos

theorem EncPrimrecCondition.fieldRangeInProof (n : EncPrimrecCondition k' E k'' G) (m : EncPrimrecCondition k F k' E) :
    (n.comp m).asIdealEqP = n.asIdealEqP * m.asIdealEqP := by
  rw [mul_comm, EncPrimrecCondition.asIdealEqP, ← show _ = (n.comp m).φ.fieldRange from RingHom.map_fieldRange n.φ m.φ]
  exact finrankIdentity_56 n _

theorem EncPrimrecCondition.surjectiveIff_3 (m : EncPrimrecCondition k F k' E) : m.asIdealEqP = 1 ↔ Function.Surjective m.φ := by
  rw [EncPrimrecCondition.asIdealEqP, ← Subfield.relfinrank_top_right, Subfield.relfinrank_eq_one_iff, top_le_iff,
    RingHom.fieldRange_eq_top_iff]

theorem EncPrimrecCondition.specIff (m : EncPrimrecCondition k F k' E) (Q : valuationSubringInProof k' E) (P : valuationSubringInProof k F) :
    m.Over Q P ↔ m.finrankBound Q = P := ⟨fun h => valuationSubringInProof.pEqQ_6 fun f hf => (h f).1 ((overFinrankBound m Q f).2 hf), fun h => h ▸ overFinrankBound m Q⟩

theorem EncPrimrecCondition.isLocalRingIffValuation_2 (m : EncPrimrecCondition k F k' E) {Q : valuationSubringInProof k' E} {P : valuationSubringInProof k F}
    (h : ∀ f, P.1 f ≤ 1 → Q.1 (m.φ f) ≤ 1) : m.finrankBound Q = P := (valuationSubringInProof.pEqQ_6 fun f hf => (overFinrankBound m Q f).1 (h f hf)).symm

theorem EncPrimrecCondition.valuePos (m : EncPrimrecCondition k F k' E) (Q : valuationSubringInProof k' E) : 0 < m.e Q := by
  have h := (m.finrankBound Q).withZeroIdentity
  by_contra! c
  have := (valuationSubringInProof.vAddIffValuation _ _).2 ((overFinrankBound m Q ((m.finrankBound Q).u ^ (-1 : ℤ))).1 ((Q.vAddIffValuation _).1 (by
    rw [map_zpow₀, Q.valuationIdentityIdentity]; exact (neg_one_mul (m.e Q)).symm ▸ neg_nonneg.2 c)))
  rw [valuationSubringInProof.valuationIdentityIdentity, h.2.1] at this
  omega

theorem EncPrimrecCondition.valuationIdentityEqComapDistinct (m : EncPrimrecCondition k F k' E) (Q : valuationSubringInProof k' E) (f : F) :
    Q.valuationIdentity (m.φ f) = m.e Q * (m.finrankBound Q).valuationIdentity f := by
  rcases eq_or_ne f 0 with rfl | pairIdentity
  · simp [valuationSubringInProof.valuationIdentity]
  obtain ⟨-, u1, u0⟩ := (m.finrankBound Q).withZeroIdentity
  have z := zpow_ne_zero (-(m.finrankBound Q).valuationIdentity f) u0
  have k : ∀ n : ℤ, 0 ≤ Q.valuationIdentity (m.φ ((f * (m.finrankBound Q).u ^ (-(m.finrankBound Q).valuationIdentity f)) ^ n)) := fun n =>
    (Q.vAddIffValuation _).2 ((overFinrankBound m Q _).2 ((valuationSubringInProof.vAddIffValuation _ _).1 (by
      rw [valuationSubringInProof.valuationIdentityIdentity, valuationSubringInProof.orderIdentity_2 _ pairIdentity z, valuationSubringInProof.valuationIdentityIdentity, u1]; simp)))
  have a := k 1
  have b := k (-1)
  rw [map_zpow₀, Q.valuationIdentityIdentity, map_mul, Q.orderIdentity_2 ((map_ne_zero _).2 pairIdentity) ((map_ne_zero _).2 z),
    map_zpow₀, Q.valuationIdentityIdentity] at a b
  rw [EncPrimrecCondition.e]
  linarith

theorem finrankBoundIff_5 (m : EncPrimrecCondition k F k' E) (Q : valuationSubringInProof k' E) (f : F) : Q.1 (m.φ f) < 1 ↔ (m.finrankBound Q).1 f < 1 := by
  rcases eq_or_ne f 0 with rfl | pairIdentity
  · simp
  rw [← Q.valuationIdentityPos ((map_ne_zero _).2 pairIdentity), ← valuationSubringInProof.valuationIdentityPos _ pairIdentity, m.valuationIdentityEqComapDistinct, mul_pos_iff_of_pos_left (m.valuePos Q)]

theorem EncPrimrecCondition.aevalIdentity_11 (m : EncPrimrecCondition k F k' E) (Q : valuationSubringInProof k' E) (f : F) :
    Q.ev (m.φ f) = m.σ ((m.finrankBound Q).ev f) := by
  rcases le_or_gt ((m.finrankBound Q).1 f) 1 with h | h
  · refine Q.optionEquivLeftEqAeval ?_
    rw [← m.comm, ← map_sub, finrankBoundIff_5]
    exact valuationSubringInProof.specMapIdentity _ h
  · rw [valuationSubringInProof.valueEqZero_124 _ h, map_zero, Q.valueEqZero_124 (not_le.1 fun c => h.not_ge ((overFinrankBound m Q f).1 c))]

theorem EncPrimrecCondition.finrankBoundIdentity_7 (n : EncPrimrecCondition k' E k'' G) (m : EncPrimrecCondition k F k' E) (Q : valuationSubringInProof k'' G) :
    (n.comp m).finrankBound Q = m.finrankBound (n.finrankBound Q) ∧ (n.comp m).e Q = n.e Q * m.e (n.finrankBound Q) := by
  have h : (n.comp m).finrankBound Q = m.finrankBound (n.finrankBound Q) :=
    ((n.comp m).specIff _ _).1 fun f => (overFinrankBound n Q _).trans (overFinrankBound m _ f)
  exact ⟨h, by rw [EncPrimrecCondition.e, h]; exact n.valuationIdentityEqComapDistinct Q _⟩

theorem EncPrimrecCondition.finrankBoundEqP (P : valuationSubringInProof k F) : (1 : EncPrimrecCondition k F k F).finrankBound P = P := EncPrimrecCondition.isLocalRingIffValuation_2 _ fun _ h => h

theorem EncPrimrecCondition.surjectiveFinrankBound_2 (m : EncPrimrecCondition k F k' E) : Function.Surjective m.finrankBound := fun P => by
  obtain ⟨t, ht, h⟩ := transcendentalIff_4 P
  obtain ⟨Q, hQ⟩ := existsHeightOneSpectrumAsIdeal (transcendentalInProof_54 m ht) 0
  rw [map_zero, sub_zero, finrankBoundIff_5] at hQ
  exact ⟨Q, (h _).1 ((valuationSubringInProof.valuationIdentityPos _ (tNeZero ht)).2 hQ)⟩

theorem EncPrimrecCondition.sMembership (m : EncPrimrecCondition k F k' E) (P : valuationSubringInProof k F) : {Q | m.finrankBound Q = P}.Finite := by
  obtain ⟨t, ht, h⟩ := transcendentalIff_4 P
  exact (rangeStep_2 (tNeZero (transcendentalInProof_54 m ht))).subset fun Q hQ =>
    ((finrankBoundIff_5 m Q t).2 ((valuationSubringInProof.valuationIdentityPos _ (tNeZero ht)).1 ((h _).2 hQ))).ne

theorem finrankBoundEqSMembership {A : Type} [AddCommMonoid A] (m : EncPrimrecCondition k F k' E) (P : valuationSubringInProof k F) (f : valuationSubringInProof k' E → A) :
    ∑ᶠ (Q) (_ : m.finrankBound Q = P), f Q = ∑ Q ∈ (m.sMembership P).toFinset, f Q :=
  finsum_mem_eq_finite_toFinset_sum f (m.sMembership P)

theorem pullEqSMembership (m : EncPrimrecCondition k F k' E) (P : valuationSubringInProof k F) :
    m.pull (mvPolynomialEqAeval P) = ∑ Q ∈ (m.sMembership P).toFinset, m.e Q • mvPolynomialEqAeval Q := by
  rw [EncPrimrecCondition.pull, Finsupp.linearCombination_single, one_smul, finrankBoundEqSMembership]

open Classical in
theorem pullEqFinrankBound (m : EncPrimrecCondition k F k' E) (P : valuationSubringInProof k F) (Q : valuationSubringInProof k' E) :
    m.pull (mvPolynomialEqAeval P) Q = if m.finrankBound Q = P then m.e Q else 0 := by
  simp [pullEqSMembership, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem EncPrimrecCondition.finrankBoundIdentity_14 (m : EncPrimrecCondition k F k' E) (P : valuationSubringInProof k F) :
    ∑ᶠ (Q) (_ : m.finrankBound Q = P), m.e Q = m.asIdealEqP := by
  classical
  obtain ⟨t, ht, h⟩ := transcendentalIff_4 P
  have p := (h P).2 rfl
  have a : (natDegreeBound k t)⁺ = P.valuationIdentity t • mvPolynomialEqAeval P := Finsupp.ext fun R => by
    change (natDegreeBound k t R)⁺ = _
    rw [valuationIdentityIdentity_3, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with c
    · simp [← c, p.le]
    · simpa using not_lt.1 fun d => c ((h R).1 d).symm
  have b : (natDegreeBound k' (m.φ t))⁺ = P.valuationIdentity t • m.pull (mvPolynomialEqAeval P) := Finsupp.ext fun Q => by
    change (natDegreeBound k' (m.φ t) Q)⁺ = _
    rw [valuationIdentityIdentity_3, m.valuationIdentityEqComapDistinct, Finsupp.smul_apply, pullEqFinrankBound]
    have := m.valuePos Q
    split_ifs with c
    · rw [c, posPart_eq_self.2 (by positivity), smul_eq_mul, mul_comm]
    · rw [smul_zero, posPart_eq_zero]
      exact mul_nonpos_of_nonneg_of_nonpos this.le (not_lt.1 fun d => c ((h _).1 d))
  have c := degreeEqFinrank_2 ht
  have d := degreeEqFinrank_2 (transcendentalInProof_54 m ht)
  rw [a] at c
  rw [b, show finrank k'⟮m.φ t⟯ E = finrank k'⟮m.φ t⟯.toSubfield E from rfl, toSubfieldIdentity, finrankIdentity_56,
    Nat.cast_mul, show finrank k⟮t⟯.toSubfield F = finrank k⟮t⟯ F from rfl, ← c, pullEqSMembership] at d
  rw [finrankBoundEqSMembership]
  refine mul_left_cancel₀ p.ne' ?_
  simpa using d

theorem EncPrimrecCondition.CharZeroMvPolynomialCondition_2.card {m : EncPrimrecCondition k F k' E} (h : m.CharZeroMvPolynomialCondition_2) (P : valuationSubringInProof k F) :
    {Q | m.finrankBound Q = P}.ncard = m.asIdealEqP := by
  have := m.finrankBoundIdentity_14 P
  rw [finrankBoundEqSMembership, Finset.sum_congr rfl fun Q _ => h Q] at this
  rw [Set.ncard_eq_toFinset_card _ (m.sMembership P)]
  simpa using this

theorem EncPrimrecCondition.pullEqPow (m : EncPrimrecCondition k F k' E) (D : Dv k F) (Q : valuationSubringInProof k' E) :
    m.pull D Q = m.e Q * D (m.finrankBound Q) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h', mul_add]
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply, pullEqFinrankBound]
    simp [Finsupp.single_apply, eq_comm, mul_comm]

theorem EncPrimrecCondition.pullIff_4 (m : EncPrimrecCondition k F k' E) (D : Dv k F) (f : F) :
    m.φ f ∈ pImpl (m.pull D) ↔ f ∈ pImpl D := by
  rcases eq_or_ne f 0 with rfl | pairIdentity
  · simp
  simp only [valuationIdentityIff_3 pairIdentity, valuationIdentityIff_3 ((map_ne_zero m.φ).2 pairIdentity), m.pullEqPow, m.valuationIdentityEqComapDistinct, ← mul_neg,
    mul_le_mul_iff_right₀ (m.valuePos _)]
  exact ⟨fun h => m.surjectiveFinrankBound_2.forall.2 h, fun h Q => h _⟩

theorem EncPrimrecCondition.pushIdentity_12 (m : EncPrimrecCondition k F k' E) (D : Dv k F) : m.push (m.pull D) = m.asIdealEqP • D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h']
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, smul_comm, pullEqSMembership,
      map_sum, ← natCast_zsmul, ← m.finrankBoundIdentity_14 P, finrankBoundEqSMembership, Finset.sum_smul]
    refine congrArg _ (Finset.sum_congr rfl fun Q hQ => ?_)
    rw [map_smul, ← (Set.Finite.mem_toFinset _).1 hQ]
    simp [EncPrimrecCondition.push]

theorem EncPrimrecCondition.pushEqDegree (m : EncPrimrecCondition k F k' E) (D : Dv k' E) : (m.push D).degree = D.degree := by
  induction D using Finsupp.induction_linear <;> simp_all [EncPrimrecCondition.push, Finsupp.mapDomain_add]

theorem EncPrimrecCondition.pullEqDegree (m : EncPrimrecCondition k F k' E) (D : Dv k F) :
    (m.pull D).degree = m.asIdealEqP * D.degree := by
  rw [← m.pushEqDegree, m.pushIdentity_12, map_nsmul, nsmul_eq_mul]

end AlgebraicFunctionFields.V

end
