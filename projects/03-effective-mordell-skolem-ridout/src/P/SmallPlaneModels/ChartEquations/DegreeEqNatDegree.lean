module
public import P.SmallPlaneModels.ChartEquations.DegreeEqAevalAeval
public import P.SmallPlaneModels.ChartEquations.MulLeftWithZero

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [submoduleInProof_4 k L]
variable {A : Dv k L} {s : Fin 3 → L} {G : k[X][Y]}

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
theorem CommGroupTopologicalSpaceOpenData.lamNeZero (h : CommGroupTopologicalSpaceOpenData A s) : s 0 ≠ 0 ∧ s 1 ≠ 0 := by
  have ht := h.transcendental
  refine ⟨fun e => ht ?_, fun e => ht ?_⟩ <;> simp [arithmeticInProof_6, e, isAlgebraic_zero]

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
private theorem maxIdentity_32 (D : Dv k L) (P : valuationSubringInProof k L) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
private theorem valuationIdentityIdentity_126 {D : Dv k L} {s₀ : L} {P : valuationSubringInProof k L} (h : WithZeroExpCondition D s₀ P) :
    P.valuationIdentity s₀ = -D P := by
  rw [valuationSubringInProof.valuationIdentity, h, WithZero.log_exp]

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
private theorem subtypeIdentityNegNeg {D : Dv k L} {s₀ : L} {P : valuationSubringInProof k L} (hs : s₀ ≠ 0)
    (h : P.valuationIdentity s₀ = -D P) : WithZeroExpCondition D s₀ P := by
  rw [WithZeroExpCondition, P.subtypeIdentity hs, h, neg_neg]

private theorem powEqSub_4 {s₀ s₁ : L} (h₀ : s₀ ≠ 0) (h₁ : s₁ ≠ 0) (m : ℕ) :
    natDegreeBound k (s₁ / s₀ ^ m) = natDegreeBound k s₁ - (m : ℤ) • natDegreeBound k s₀ := by
  rw [div_eq_mul_inv, mulEqEval h₁ (inv_ne_zero (pow_ne_zero _ h₀)), ← zpow_natCast, ← zpow_neg,
    powIdentity_28, neg_smul, sub_eq_add_neg]

theorem addIdentity_423 {s₀ s₁ : L} (h₀ : s₀ ∈ pImpl A) (h₁ : s₁ ∈ pImpl A) (hneInProof : s₀ ≠ 0) (hValueNeZero_31 : s₁ ≠ 0)
    (transcendentalAlgebraMap_9 : ∀ P, WithZeroExpCondition A s₀ P ∨ WithZeroExpCondition A s₁ P) : (natDegreeBound k (s₁ / s₀))⁻ = natDegreeBound k s₀ + A := by
  ext P
  have e := powEqSub_4 (k := k) hneInProof hValueNeZero_31 1
  rw [pow_one] at e
  have a := (valuationIdentityIff_3 hneInProof).1 h₀ P
  have b := (valuationIdentityIff_3 hValueNeZero_31).1 h₁ P
  rw [maxIdentity_32, e, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, valuationIdentityIdentity_3,
    valuationIdentityIdentity_3]
  rcases transcendentalAlgebraMap_9 P with c | c <;> have := valuationIdentityIdentity_126 c <;> simp <;> omega

theorem CommGroupTopologicalSpaceOpenData.zeroAddEq (h : CommGroupTopologicalSpaceOpenData A s) : (natDegreeBound k (arithmeticInProof_6 s))⁻ = natDegreeBound k (s 0) + A :=
  addIdentity_423 (h.mem 0) (h.mem 1) h.lamNeZero.1 h.lamNeZero.2 h.free

theorem CommGroupTopologicalSpaceOpenData.finrankIdentity_3 (h : CommGroupTopologicalSpaceOpenData A s) : (finrank k⟮arithmeticInProof_6 s⟯ L : ℤ) = A.degree := by
  rw [← degreeEqFinrank h.transcendental, h.zeroAddEq, map_add, pderivLeTotalDegree, zero_add]

theorem CommGroupTopologicalSpaceOpenData.iffMaxIdentityFinsupp (h : CommGroupTopologicalSpaceOpenData A s) (P : valuationSubringInProof k L) :
    P.1 (arithmeticInProof_6 s) ≤ 1 ↔ WithZeroExpCondition A (s 0) P := by
  have e := congrArg (· P) h.zeroAddEq
  simp only [maxIdentity_32, Finsupp.add_apply, valuationIdentityIdentity_3] at e
  rw [← valuationSubringInProof.vAddIffValuation]
  constructor
  · intro hx
    exact subtypeIdentityNegNeg h.lamNeZero.1 (by omega)
  · intro hx
    have := valuationIdentityIdentity_126 hx
    omega

theorem CommGroupTopologicalSpaceOpenData.placeIff (h : CommGroupTopologicalSpaceOpenData A s) (m : ℕ) (w : L) :
    w ∈ pImpl ((m : ℤ) • A) ↔ w / s 0 ^ m ∈ pImpl ((m : ℤ) • (natDegreeBound k (arithmeticInProof_6 s))⁻) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [zero_div, Submodule.zero_mem]
  rw [addIff_4 hw, addIff_4 (div_ne_zero hw (pow_ne_zero _ h.lamNeZero.1)),
    powEqSub_4 h.lamNeZero.1 hw, h.zeroAddEq, smul_add]
  abel_nf

theorem CommGroupTopologicalSpaceOpenData.placeIffMemMem (h : CommGroupTopologicalSpaceOpenData A s) : arithmeticInProof_10 s ∈ pImpl (natDegreeBound k (arithmeticInProof_6 s))⁻ := by
  simpa [arithmeticInProof_10] using (h.placeIff 1 (s 2)).1 (by simpa using h.mem 2)

theorem CommGroupTopologicalSpaceOpenData.existsTranscendentalCastNatCast (h : CommGroupTopologicalSpaceOpenData A s) (hn : (A.degree : k) ≠ 0) :
    ∃ G, CoeffConditionNatDegreeMvData A s G := by
  have hsep : CoeffSubfieldCondition k (arithmeticInProof_6 s) := finrankPosOfNeZero h.transcendental
    h.intermediateFieldEqTop (by rwa [← Int.cast_natCast, h.finrankIdentity_3])
  obtain ⟨G, hG, hd⟩ := existsCoeffConditionNatDegree hsep h.intermediateFieldEqTop h.placeIffMemMem
  exact ⟨G, h, hG, hd, hsep⟩

theorem CoeffConditionNatDegreeMvData.natDegreeEqDegree (h : CoeffConditionNatDegreeMvData A s G) : (G.natDegree : ℤ) = A.degree := by
  rw [h.finsuppEqAdd.natDegree_eq, h.finrankIdentity_3]

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
theorem CoeffConditionNatDegreeMvData.valueNeZero_119 (h : CoeffConditionNatDegreeMvData A s G) : natDegreeAevalAeval s G ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ h.lamNeZero.1) (h.finsuppEqAdd.aevalAevalIff.2 h.mvPolynomialInProof_17)

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
theorem CoeffConditionNatDegreeMvData.natDegreeIdentity_12 (h : CoeffConditionNatDegreeMvData A s G) :
    natDegreeAevalAeval s G = s 0 * rangeNatDegree_3 (G.natDegree - 1) (derivative G) (s 0) (s 1) (s 2) := by
  rw [h.coeffConditionNatDegree.derivPowerSeries.aevalIdentity_66 h.lamNeZero.1, natDegreeAevalAeval, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel h.finsuppEqAdd.natDegreePos]
  rfl

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
private theorem powMembership_54 {u : L} (hu : u ∈ pImpl A) (i : ℕ) : u ^ i ∈ pImpl ((i : ℤ) • A) := by
  induction i with
  | zero => simpa using withZeroIff.2 fun P => by simp
  | succ i ih => simpa [pow_succ, add_smul] using mulMemAdd_2 ih hu

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
theorem submoduleSumMemMem_2 {w u v : L} (hw : w ∈ pImpl A) (hu : u ∈ pImpl A) (hvImpl : v ∈ pImpl A) (d : ℕ)
    (q : k[X][Y]) : rangeNatDegree_3 d q w u v ∈ pImpl ((d : ℤ) • A) := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  simp only [Finset.mem_range] at hi hj
  rw [mul_assoc, mul_assoc, ← Algebra.smul_def, ← mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  have e : (i : ℤ) • A + (j : ℤ) • A + ((d - i - j : ℕ) : ℤ) • A = (d : ℤ) • A := by
    rw [← add_smul, ← add_smul]
    congr 1
    omega
  exact e ▸ mulMemAdd_2 (mulMemAdd_2 (powMembership_54 hu i) (powMembership_54 hvImpl j)) (powMembership_54 hw _)

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
theorem CoeffConditionNatDegreeMvData.natDegreeMembership (h : CoeffConditionNatDegreeMvData A s G) :
    natDegreeAevalAeval s G ∈ pImpl ((G.natDegree : ℤ) • A) := by
  have e : A + ((G.natDegree - 1 : ℕ) : ℤ) • A = (G.natDegree : ℤ) • A := by
    have := h.finsuppEqAdd.natDegreePos
    rw [show ((G.natDegree : ℕ) : ℤ) = 1 + ((G.natDegree - 1 : ℕ) : ℤ) by omega, add_smul, one_smul]
  rw [h.natDegreeIdentity_12, ← e]
  exact mulMemAdd_2 (h.mem 0) (submoduleSumMemMem_2 (h.mem 0) (h.mem 1) (h.mem 2) _ _)

theorem CoeffConditionNatDegreeMvData.natDegreeIff (h : CoeffConditionNatDegreeMvData A s G) (P : valuationSubringInProof k L) :
    WithZeroExpCondition ((G.natDegree : ℤ) • A) (natDegreeAevalAeval s G) P ↔ MvPolynomialSubtypeCondition (arithmeticInProof_6 s) (arithmeticInProof_10 s) G P := by
  set n := G.natDegree
  set gy := aevalAeval (arithmeticInProof_6 s) (arithmeticInProof_10 s) (derivative G)
  have hn := h.finsuppEqAdd.natDegreePos
  have h0 := h.lamNeZero.1
  have hg : gy ≠ 0 := h.finsuppEqAdd.aevalAevalIff.2 h.mvPolynomialInProof_17
  have hCoeffEqBy : s 0 ^ (n - 1) * gy ∈ pImpl (((n - 1 : ℕ) : ℤ) • A) := by
    have := submoduleSumMemMem_2 (h.mem 0) (h.mem 1) (h.mem 2) (n - 1) (derivative G)
    rwa [h.coeffConditionNatDegree.derivPowerSeries.aevalIdentity_66 h0] at this
  have b₀ := (valuationIdentityIff_3 h0).1 (h.mem 0) P
  have b₁ := (valuationIdentityIff_3 (mul_ne_zero (pow_ne_zero _ h0) hg)).1 hCoeffEqBy P
  have o₁ : P.valuationIdentity (s 0 ^ (n - 1) * gy) = ((n - 1 : ℕ) : ℤ) * P.valuationIdentity (s 0) + P.valuationIdentity gy := by
    rw [P.orderIdentity_2 (pow_ne_zero _ h0) hg, ← zpow_natCast, P.valuationIdentityIdentity]
  have o : P.valuationIdentity (natDegreeAevalAeval s G) = (n : ℤ) * P.valuationIdentity (s 0) + P.valuationIdentity gy := by
    rw [natDegreeAevalAeval, P.orderIdentity_2 (pow_ne_zero _ h0) hg, ← zpow_natCast, P.valuationIdentityIdentity]
  have hgy : P.1 gy = 1 ↔ P.valuationIdentity gy = 0 := by
    rw [P.subtypeIdentity hg, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]
  rw [MvPolynomialSubtypeCondition, h.iffMaxIdentityFinsupp, hgy]
  simp only [Finsupp.smul_apply, smul_eq_mul] at b₁ ⊢
  have cn : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  rw [cn] at o₁ b₁
  constructor
  · intro hx
    have e := valuationIdentityIdentity_126 hx
    simp only [Finsupp.smul_apply, smul_eq_mul] at e
    have a₀ : P.valuationIdentity (s 0) = -A P := by nlinarith
    refine ⟨subtypeIdentityNegNeg h0 a₀, ?_⟩
    rw [a₀] at o o₁
    linarith
  · rintro ⟨hx, hy⟩
    refine subtypeIdentityNegNeg (h.valueNeZero_119) ?_
    rw [o, valuationIdentityIdentity_126 hx, hy]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    ring

theorem CoeffConditionNatDegreeMvData.degreeEqNatDegree (h : CoeffConditionNatDegreeMvData A s G) {m : ℕ} {w : L}
    (hw : w ∈ pImpl ((m : ℤ) • A)) :
    ∃ q : k[X][Y], q.degree < G.natDegree ∧ CoeffCondition_5 (m + G.natDegree - 1) q ∧
      w * rangeNatDegree_3 (G.natDegree - 1) (derivative G) (s 0) (s 1) (s 2) =
        rangeNatDegree_3 (m + G.natDegree - 1) q (s 0) (s 1) (s 2) := by
  have h0 := h.lamNeZero.1
  obtain ⟨q, hq, hd, e⟩ := h.finsuppEqAdd.degreeEqAevalAeval h.coeffConditionNatDegree h.mvPolynomialInProof_17
    ((h.placeIff m w).1 hw)
  refine ⟨q, hq, hd, ?_⟩
  rw [h.coeffConditionNatDegree.derivPowerSeries.aevalIdentity_66 h0, hd.aevalIdentity_66 h0, ← arithmeticInProof_6, ← arithmeticInProof_10, ← e,
    Nat.add_sub_assoc h.finsuppEqAdd.natDegreePos, pow_add]
  field_simp

end Arithmetic.CurveReduction
