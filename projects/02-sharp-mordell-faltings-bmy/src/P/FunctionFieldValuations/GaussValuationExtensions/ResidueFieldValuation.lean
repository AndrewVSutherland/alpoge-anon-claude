import P.FunctionFieldValuations.GaussValuationExtensions.AlgebraicIndependentIdentity

noncomputable section
namespace Arithmetic.FunctionFieldValuations.ResidueFieldResidueTheory
open IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem aevalIdentity_34 {t : L} (ht : Transcendental K t) {ι : Type} (s : Finset ι) (a : ι → K⟮t⟯) :
    ∃ D : K[X], D ≠ 0 ∧ ∀ i ∈ s, ∃ q : K[X], aeval t q = algebraMap K⟮t⟯ L (a i) * aeval t D := by
  classical
  obtain ⟨_, _, _, _, e⟩ := AlgebraicFunctionFields.V.algebraMapEqAeval_3 (k := K) (F := L) ht
  obtain ⟨⟨D, hD⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors K[X]) (s.image a)
  refine ⟨D, nonZeroDivisors.ne_zero hD, fun i hi => ?_⟩
  obtain ⟨q, hq⟩ := h (a i) (Finset.mem_image_of_mem a hi)
  refine ⟨q, ?_⟩
  have := congrArg (algebraMap K⟮t⟯ L) hq
  rw [← IsScalarTower.algebraMap_apply, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply, e, e] at this
  rw [this, mul_comm]

theorem polynomialIdentityEqIsLocalRing (V : OrderEmbOfFinCondition L W) {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ V.V) :
    (∑ i ∈ s, f i) ∈ V.V ∧ V.polynomialIdentity (∑ i ∈ s, f i) = ∑ i ∈ s, V.polynomialIdentity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨zero_mem _, V.polynomialIdentityEqZero⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem h0 h1, by rw [V.polynomialIdentityIdentity_2 h0 h1, h2]⟩

theorem aEqB_12 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {u w : Γ} {n : ℕ} (hn : n ≠ 0)
    (h : u ^ n = w ^ n) : u = w := by
  rcases lt_trichotomy u w with h' | h' | h'
  · exact absurd h (pow_lt_pow_left₀ h' zero_le hn).ne
  · exact h'
  · exact absurd h (pow_lt_pow_left₀ h' zero_le hn).ne'

theorem valuationIdentity_249 [IsAlgClosed K] (V : OrderEmbOfFinCondition L W) {x : L} (x0 : x ≠ 0) {ci cjImpl : K} (hci : ci ≠ 0) {i j : ℕ}
    (hij : j < i) (h : V.V.valuation (algebraMap K L ci) * V.V.valuation x ^ i =
      V.V.valuation (algebraMap K L cjImpl) * V.V.valuation x ^ j) :
    ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = j + (m + 1) := ⟨i - j - 1, by omega⟩
  have hx : V.V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 x0
  have hci' : V.V.valuation (algebraMap K L ci) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hci)
  rw [pow_add] at h
  have h' : (V.V.valuation (algebraMap K L ci) * V.V.valuation x ^ (m + 1)) * V.V.valuation x ^ j =
      V.V.valuation (algebraMap K L cjImpl) * V.V.valuation x ^ j := by
    rw [← h, mul_assoc, mul_comm (V.V.valuation x ^ (m + 1))]
  have h2 := mul_right_cancel₀ (pow_ne_zero j hx) h'
  have h3 : V.V.valuation x ^ (m + 1) = V.V.valuation (algebraMap K L cjImpl) / V.V.valuation (algebraMap K L ci) :=
    eq_div_of_mul_eq hci' (by rw [mul_comm]; exact h2)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (cjImpl / ci) (Nat.succ_pos m)
  refine ⟨b, aEqB_12 (Nat.succ_ne_zero m) ?_⟩
  rw [h3, ← map_pow, ← map_pow, hb, map_div₀, map_div₀]

theorem valueImpl [IsAlgClosed K] [AlgebraicFunctionFields.V.submoduleInProof_4 K L] [IsAlgClosed (ResidueField W)] (V : OrderEmbOfFinCondition L W) (x : L) :
    ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a) := by
  classical
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, by simp⟩
  obtain ⟨t, ht⟩ := V.factorialBound
  have htrImpl := transcendentalInProof_19 V ht
  have := AlgebraicFunctionFields.V.finiteDimensionalInProof htrImpl
  obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K⟮t⟯) x
  obtain ⟨D, hD, hq⟩ := aevalIdentity_34 htrImpl (Finset.range (p.natDegree + 1)) (fun i => p.coeff i)
  choose! q hq using hq
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), aeval t (q i) * x ^ i = 0 := by
    calc _ = ∑ i ∈ Finset.range (p.natDegree + 1), aeval t D * (p.coeff i • x ^ i) :=
          Finset.sum_congr rfl fun i hi => by rw [hq i hi, Algebra.smul_def]; ring
      _ = 0 := by rw [← Finset.mul_sum, ← aeval_eq_sum_range, hpx, mul_zero]
  have hNeInProof : ∀ i ∈ Finset.range (p.natDegree + 1), p.coeff i ≠ 0 → aeval t (q i) * x ^ i ≠ 0 :=
    fun i hi hc => by
      rw [hq i hi]
      exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hc) fun e => htrImpl ⟨D, hD, e⟩) (pow_ne_zero _ x0)
  have hvalImpl : ∀ i, aeval t (q i) * x ^ i ≠ 0 → ∃ c : K, c ≠ 0 ∧
      V.V.valuation (aeval t (q i) * x ^ i) = V.V.valuation (algebraMap K L c) * V.V.valuation x ^ i :=
    fun i h => by
      have hq0Impl : q i ≠ 0 := by rintro e; rw [e, map_zero, zero_mul] at h; exact h rfl
      obtain ⟨c, c0, hc, -⟩ := cNeValuation V ht (q i) hq0Impl
      exact ⟨c, c0, by rw [map_mul, map_pow, hc]⟩
  have hlm := Finset.self_mem_range_succ p.natDegree
  obtain ⟨i1Impl, hi1, hmax⟩ := (Finset.range (p.natDegree + 1)).exists_max_image
    (fun i => V.V.valuation (aeval t (q i) * x ^ i)) ⟨_, hlm⟩
  have hlead := hNeInProof _ hlm (by rwa [coeff_natDegree, Ne, leadingCoeff_eq_zero])
  have h1 : aeval t (q i1Impl) * x ^ i1Impl ≠ 0 := fun e =>
    hlead ((Valuation.zero_iff _).1 (le_antisymm ((hmax _ hlm).trans (by rw [e, map_zero])) zero_le))
  obtain ⟨j, -, hji, hOneBound_32⟩ : ∃ j ∈ Finset.range (p.natDegree + 1), j ≠ i1Impl ∧
      V.V.valuation (aeval t (q j) * x ^ j) = V.V.valuation (aeval t (q i1Impl) * x ^ i1Impl) := by
    by_contra! H
    have hlt : ∀ j ∈ (Finset.range (p.natDegree + 1)).erase i1Impl,
        V.V.valuation (aeval t (q j) * x ^ j) < V.V.valuation (aeval t (q i1Impl) * x ^ i1Impl) := fun j hj =>
      lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj))
        (H j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    have hl := Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).2 h1) hlt
    have e2 := congrArg V.V.valuation hsum
    rw [← Finset.add_sum_erase _ _ hi1, Valuation.map_add_eq_of_lt_left _ hl, map_zero] at e2
    exact (Valuation.ne_zero_iff _).2 h1 e2
  have hj0 : aeval t (q j) * x ^ j ≠ 0 := fun e => by
    rw [e, map_zero, eq_comm, Valuation.zero_iff] at hOneBound_32; exact h1 hOneBound_32
  obtain ⟨ci, hInvNeZeroDistinct_2, hci⟩ := hvalImpl i1Impl h1
  obtain ⟨cjImpl, hResidueField_5, hcj⟩ := hvalImpl j hj0
  rw [hci, hcj] at hOneBound_32
  rcases lt_or_gt_of_ne hji with h | h
  · exact valuationIdentity_249 V x0 hInvNeZeroDistinct_2 h hOneBound_32.symm
  · exact valuationIdentity_249 V x0 hResidueField_5 h hOneBound_32

theorem algebraMapIdentity_143 [IsAlgClosed K] [AlgebraicFunctionFields.V.submoduleInProof_4 K L] [IsAlgClosed (ResidueField W)] (V : OrderEmbOfFinCondition L W) {t : L}
    (ht : MatrixAlgCondition K V.V t) (s : Finset V.AlgebraicClosureMvPolynomialCarrier)
    (hs : LinearIndependent (ResidueField W)⟮V.polynomialIdentity t⟯ fun i : s => (i : V.AlgebraicClosureMvPolynomialCarrier))
    (l : V.AlgebraicClosureMvPolynomialCarrier → L) (hl : ∀ y, l y ∈ V.V ∧ V.polynomialIdentity (l y) = y) : LinearIndependent K⟮t⟯ fun i : s => l i := by
  classical
  have htrImpl := transcendentalInProof_19 V ht
  have hτ := (transcendentalIff V t).1 ht
  rw [linearIndependent_iff'] at hs ⊢
  intro s' g hg i0 hi0Impl
  by_contra hg0
  obtain ⟨D, hD, hq⟩ := aevalIdentity_34 htrImpl s' g
  choose! q hq using hq
  have hrel : ∑ i ∈ s', aeval t (q i) * l i = 0 := by
    calc _ = ∑ i ∈ s', aeval t D * (g i • l i) :=
          Finset.sum_congr rfl fun i hi => by rw [hq i hi, Algebra.smul_def]; ring
      _ = 0 := by rw [← Finset.mul_sum, hg, mul_zero]
  have hq0Impl : q i0 ≠ 0 := fun e => by
    have := hq i0 hi0Impl
    rw [e, map_zero, eq_comm] at this
    exact mul_ne_zero ((_root_.map_ne_zero _).2 hg0) (fun e => htrImpl ⟨D, hD, e⟩) this
  obtain ⟨c, -, p, hp, i1Impl, hi1, n, hn⟩ := comapEqOne (W := W) s' q ⟨i0, hi0Impl, hq0Impl⟩
  have hmem : ∀ i ∈ s', aeval t ((p i).map W.subtype) * l i ∈ V.V := fun i _ =>
    mul_mem (aevalIdentity_108 V ht.1 (p i)).1 (hl i).1
  have hEvalIdentity_2 : ∑ i ∈ s', aeval t ((p i).map W.subtype) * l i = 0 := by
    calc _ = ∑ i ∈ s', algebraMap K L c⁻¹ * (aeval t (q i) * l i) :=
          Finset.sum_congr rfl fun i hi => by rw [hp i hi, map_mul, aeval_C, mul_assoc]
      _ = 0 := by rw [← Finset.mul_sum, hrel, mul_zero]
  have hred := (polynomialIdentityEqIsLocalRing V s' _ hmem).2
  rw [hEvalIdentity_2, V.polynomialIdentityEqZero] at hred
  have h0 : ∑ i ∈ s', aeval (AdjoinSimple.gen (ResidueField W) (V.polynomialIdentity t)) ((p i).map (residue W)) •
      (i : V.AlgebraicClosureMvPolynomialCarrier) = 0 := by
    rw [hred]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [V.polynomialIdentityIdentity (aevalIdentity_108 V ht.1 (p i)).1 (hl i).1, (aevalIdentity_108 V ht.1 (p i)).2, (hl i).2,
      Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have key := congrArg (algebraMap _ V.AlgebraicClosureMvPolynomialCarrier) (hs s' _ h0 i1Impl hi1)
  rw [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at key
  refine hτ ⟨(p i1Impl).map (residue W), fun e => ?_, key⟩
  have := congrArg (fun r => r.coeff n) e
  simp [coeff_map, hn] at this

theorem instMulIdentityCard [IsAlgClosed K] [AlgebraicFunctionFields.V.submoduleInProof_4 K L] [IsAlgClosed (ResidueField W)] (V : OrderEmbOfFinCondition L W) :
    AlgebraicFunctionFields.V.submoduleInProof_4 (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier := by
  obtain ⟨t, ht⟩ := V.factorialBound
  have := AlgebraicFunctionFields.V.finiteDimensionalInProof (transcendentalInProof_19 V ht)
  choose l hl1Impl hl2Impl using V.yIdentity_7
  refine ⟨⟨V.polynomialIdentity t, (transcendentalIff V t).1 ht, ?_⟩⟩
  refine Module.rank_lt_aleph0_iff.1 ((_root_.rank_le (n := finrank K⟮t⟯ L) fun s hs => ?_).trans_lt
    (Cardinal.natCast_lt_aleph0))
  have := (algebraMapIdentity_143 V ht s hs l fun y => ⟨hl1Impl y, hl2Impl y⟩).fintype_card_le_finrank
  simpa using this

end Arithmetic.FunctionFieldValuations.ResidueFieldResidueTheory
