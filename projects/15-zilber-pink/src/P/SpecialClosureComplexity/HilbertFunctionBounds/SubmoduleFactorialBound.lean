import P.SpecialClosureComplexity.HilbertFunctionBounds.SubgroupZModPolynomialIdentity

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity
open Matrix
theorem subgroupZModLePow_2 (D : Dt) {c : ℕ} (hc : PureShimuraBounds.NumberFieldFullCondition.submoduleConditionSubringSubgroup D c) : ∀ (x : MatrixMvPolynomialCondition D.n ℝ) (δ : FlipCondition D.n ℚ) (B : ℕ), D.Hom D δ → x ∈ D.X →
    (∀ y ∈ D.X, W.aevalIff_2 δ y = y ↔ y = x) → AdelicGaloisAction.SubmoduleSpanCondition (linearMapKer_2 δ) B →
      ∃ t : MatrixMvPolynomialCondition D.n ℤ, E.IntermediateFieldMatrixSubmoduleData D ⊤ t x ∧ ∀ i, |t i| ≤ (B + rangeTotalDegree D + 2) ^ c := by
  classical
  intro x δ B hδ hx hfix hIdealExistsLeMaximal
  have hxV : x ∈ submoduleInProof_2 (linearMapKer_2 δ) := submoduleIffAevalIff.2 ((hfix x hx).2 rfl)
  have ex : ∃ j, ∃ a ∈ linearMapKer_2 δ, MvPolynomial.eval a (mvPolynomialInProof_425 D.L j) ≠ 0 :=
    ⟨D.n, 0, Submodule.zero_mem _, mvPolynomialNeZero_30 D 0⟩
  have hMulLeAdd := Nat.find_spec ex
  have hle : Nat.find ex ≤ D.n := Nat.find_min' ex ⟨0, Submodule.zero_mem _, mvPolynomialNeZero_30 D 0⟩
  have hlowImpl : ∀ j < Nat.find ex, ∀ a ∈ linearMapKer_2 δ, MvPolynomial.eval a (mvPolynomialInProof_425 D.L j) = 0 := by
    intro j hj a ha
    by_contra hNeInProof
    exact Nat.find_min ex hj ⟨a, ha, hNeInProof⟩
  have hsub : D.Sub (linearMapKer_2 δ) := fun u hu u' hu' => iffLinearMapMemKer.2 (by
    rw [Matrix.mulVec_mulVec, hδ.1 u, ← Matrix.mulVec_mulVec, iffLinearMapMemKer.1 hu, iffLinearMapMemKer.1 hu'])
  have hNormalIdentity : D.SubSubmoduleCondition (linearMapKer_2 δ) x := by
    refine ⟨hx, hsub, fun u hu => ?_⟩
    have key : ∀ y ∈ submoduleInProof_2 (linearMapKer_2 δ), ad D.L ℝ y *ᵥ isAdicCompleteIdeal u ∈ submoduleInProof_2 (linearMapKer_2 δ) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, hvImpl, rfl⟩ := hy
        rw [PureShimura.TorCondition.matrixIdentity_12, ← PureShimura.TorCondition.matrixIdentity_113]
        exact PureShimura.TorCondition.toRMemSubmodule (hsub v hvImpl u hu)
      | zero => simp [PureShimura.L.valueEqZero]
      | add y z _ _ hy hz =>
        rw [PureShimura.L.addIdentity_2, Matrix.add_mulVec]
        exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        rw [PureShimura.L.matrixMapSmulEq, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ hy
    exact key x hxV
  have hκ : (mvPolynomialInProof_425 D.L (Nat.find ex)).totalDegree ≤ rangeTotalDegree D :=
    Finset.single_le_sum (f := fun j => (mvPolynomialInProof_425 D.L j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  obtain ⟨t, x', hx', hPowBound_161, hEvalGtElim, hbdImpl⟩ := hc (linearMapKer_2 δ) x B (rangeTotalDegree D) _ hNormalIdentity hIdealExistsLeMaximal hκ hMulLeAdd
  have e : x' = x := by
    refine (hfix x' hx'.1).1 (submoduleIffAevalIff.1 ?_)
    have := Submodule.add_mem _ hx'.2 hxV
    rwa [sub_add_cancel] at this
  subst e
  exact ⟨t, submoduleMemTop δ x' (connectedComponentIn_subset _ _ hx) hxV _ hlowImpl t hPowBound_161 hEvalGtElim, hbdImpl⟩
end PureShimura.SpecialClosureComplexity
namespace PureShimura.SpecialClosureComplexity.CastIteTraceOneTheory
open Matrix PureShimura.L
open HeckeWronskians.E (LtPowSelfCondition)
open SubgroupZModCondition (isAlgebraicIff)
theorem mvPolynomialEqAlgebraMap_4 {submoduleInProof_30 : ℕ} {D : Dt} (totalDegreeEqElim : PureShimuraBounds.NumberFieldFullCondition.SizedSubringUnivDescPochhammerClass D submoduleInProof_30) (kroneckerMapEqTrace : PureShimuraBounds.NumberFieldFullCondition.FinrankSubringCondition) {C : ℝ} (_ : ⌈C⌉₊ ≤ submoduleInProof_30) (c : ℝ) : ∃ b ≤ PureShimuraBounds.A 30 submoduleInProof_30, ∀ P,
    PureShimuraBounds.NumberFieldFullCondition.B.subgroupZModPolynomialIdentity D P P c C → ∀ x (δ δ' : FlipCondition D.n ℚ) (N : ℕ) A B, D.KillingFormToSubmoduleCondition P c x →
    x ∈ D.X → D.Hom D δ → δ * δ' = 1 → 0 < N → isAlgebraicIff A = (N : ℚ) • δ → isAlgebraicIff B = (N : ℚ) • δ' → (∀ y ∈ D.X, matrixInProof_4 δ *ᵥ y = y ↔ y = x) →
    ∃ t : MatrixMvPolynomialCondition D.n ℤ, E.IntermediateFieldMatrixSubmoduleData D ⊤ t x ∧ |t ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ) := by
  have factorialBoundIdentity := totalDegreeEqElim.factorialBound
  have := totalDegreeEqElim.sz.1
  obtain ⟨c₁, _, h₁⟩ := kroneckerMapEqTrace D.n submoduleInProof_30 factorialBoundIdentity this
  obtain ⟨c₂, _, h₂⟩ := totalDegreeEqElim.subgroupZModEqSingle
  replace h₂ := subgroupZModLePow_2 D h₂
  obtain ⟨b, fromBlocksIdentity, hb⟩ := PureShimuraBounds.NumberFieldFullCondition.B.evalLePow_3 (f := fun q => (∑ i, ∑ j, (isKillingDistinct D.L ℤ i j).natAbs) *
    (((⌈C⌉₊ * (q * q * (D.n + 1)) + q + 2) ^ c₁ + rangeTotalDegree D + 2) ^ c₂) ^ 2) (by repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply MaxStepsIsLeTheory.HFCondition.add | apply MaxStepsIsLeTheory.HFCondition.mul | apply MaxStepsIsLeTheory.HFCondition.pow)
  refine ⟨b, fromBlocksIdentity.trans (by
    have := PureShimuraBounds.NumberFieldFullCondition.B.natAbsBound_14 factorialBoundIdentity totalDegreeEqElim.sz
    have : rangeTotalDegree D ≤ PureShimuraBounds.A 2 submoduleInProof_30 := (PureShimuraBounds.NumberFieldFullCondition.B.zilberPinkHeightsIdentity D).trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
    beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun P hC x δ δ' N A B r m h i inlInr_2 a a' f => ?_⟩
  have i' : matrixInProof_4 δ * matrixInProof_4 δ' = 1 := by rw [← mulIdentity_4, i]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have measurableGtMvPolynomial : (matrixInProof_4 δ)ᵀ * D.summableGtExp (matrixInProof_4 δ *ᵥ x) = D.summableGtExp x * matrixInProof_4 δ' := by
    change _ * -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L _) = -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L x) * _
    rw [MvPolynomialIsHomogeneousCondition.matrixInProof_21 (matrixIdentity_14 h) i', mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, MvPolynomialIsHomogeneousCondition.isKillingDistinct (matrixIdentity_14 h) i']
  rw [(f x m).2 rfl] at measurableGtMvPolynomial
  have boundedDegreePolynomial : B * A = (N * N : ℤ) • 1 := Matrix.ext fun p q => Int.cast_injective (α := ℚ) (by
    have := congrFun₂ (mulIdentity_7 B A) p q
    rw [a, a', smul_mul_smul_comm, mul_eq_one_comm.1 i] at this
    refine this.trans ?_
    simp only [Matrix.smul_apply, one_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero])
  have valuationLePow := hC x x A B (N * N * (D.n + 1) : ℕ) r r (by rw [algebraMapEqSingle a, algebraMapEqSingle a', transpose_smul, smul_mul_assoc, mul_smul_comm, measurableGtMvPolynomial])
    (by positivity) (by
      rw [boundedDegreePolynomial, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast Nat.mul_le_mul_left _ D.n.le_succ)
  have addBound_2 : AdelicGaloisAction.FiniteDimensionalMatrixCondition.CutOutInWeightImpl (linearMapKer_2 δ) (⌈C⌉₊ * (N * N * (D.n + 1)) + N) := by
    refine ⟨Set.range (A - (N : ℤ) • (1 : FlipCondition D.n ℤ) : FlipCondition D.n ℤ), ?_, fun v => ?_⟩
    · rintro _ ⟨p, rfl⟩ q
      have l : |A p q| ≤ (⌈C⌉₊ * (N * N * (D.n + 1)) : ℕ) := by
        exact_mod_cast (valuationLePow p q).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
      rw [Matrix.sub_apply, Nat.cast_add]
      refine (abs_sub _ _).trans (add_le_add l ?_)
      rw [Matrix.smul_apply, one_apply]
      split_ifs <;> simp
    · rw [iffLinearMapMemKer, ← sub_eq_zero, funext_iff]
      refine (forall_congr' fun p => ?_).trans Set.forall_mem_range.symm
      have : zeroLocusGt ((A - (N : ℤ) • (1 : FlipCondition D.n ℤ) : FlipCondition D.n ℤ) p) = (N : ℚ) • (δ - 1 : FlipCondition D.n ℚ) p := funext fun q => by
        have : (A p q : ℚ) = N * δ p q := congrFun₂ a p q
        simp only [zeroLocusGt, Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply, one_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, this,
          Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub]
      rw [this, dotProduct_smul, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 inlInr_2.ne'), dotProduct_comm]
      exact Eq.congr_left (congrFun (show δ *ᵥ v - v = (δ - 1) *ᵥ v by rw [sub_mulVec, one_mulVec]) p)
  obtain ⟨t, p, s⟩ := h₂ x δ _ h m f (h₁ _ _ addBound_2)
  refine ⟨t, p, le_trans ?_ (Int.ofNat_le.2 (hb N))⟩
  beta_reduce
  rw [Nat.cast_mul, Nat.cast_pow _ 2, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  generalize (_ + _ + 2 : ℤ) ^ c₂ = Y at s ⊢
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, Int.natCast_natAbs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [mul_left_comm, abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (s i) (s j) (abs_nonneg _) ((abs_nonneg _).trans (s i))) (abs_nonneg _)
theorem existsSubMembershipArithmeticAction {submoduleInProof_30 : ℕ} {D : Dt} (totalDegreeEqElim : PureShimuraBounds.NumberFieldFullCondition.SizedSubringUnivDescPochhammerClass D submoduleInProof_30) (kroneckerMapEqTrace : PureShimuraBounds.NumberFieldFullCondition.FinrankSubringCondition) :
    ∃ b ≤ PureShimuraBounds.A 30 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.valuationLePow (fun h : AevalIffCondition_2 ∧ InvariantKernel.PlaceValuationIdentityCondition D => h.1 D h.2) b := by
  obtain ⟨c, PP, fractionRingAlgebraMap, -, -, C, cbImpl, bs⟩ := PureShimuraBounds.NumberFieldFullCondition.B.polynomialIdentity totalDegreeEqElim.red
  obtain ⟨b, fromBlocksIdentity, hb⟩ := mvPolynomialEqAlgebraMap_4 totalDegreeEqElim kroneckerMapEqTrace cbImpl c
  refine ⟨b, fromBlocksIdentity, fun x δ N h ⟨inlInr_2, d, A, B, a, a'⟩ m f => ?_⟩
  obtain ⟨γ, g, P, hP, r⟩ := fractionRingAlgebraMap x m
  have u := AdelicGaloisAction.MvPolynomialBallCondition.subgroupEquiv_2 g
  have u' := AdelicGaloisAction.MvPolynomialBallCondition.subgroupEquiv_2 (inv_mem g)
  have e : ∀ y, matrixInProof_4 (algebraMapIffMul γ * δ * algebraMapIffMul γ⁻¹) *ᵥ y = arithmeticAction γ (matrixInProof_4 δ *ᵥ arithmeticAction γ⁻¹ y) := fun y => by
    rw [mulIdentity_4, mulIdentity_4, ← mulVec_mulVec, ← mulVec_mulVec, congrFun (TorCondition.matrixEqArithmeticAction γ), congrFun (TorCondition.matrixEqArithmeticAction γ⁻¹)]
  have k : ∀ y, arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := fun y => by rw [← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval]
  have k' : ∀ y, arithmeticAction γ (arithmeticAction γ⁻¹ y) = y := fun y => by rw [← TorCondition.arithmeticActionIdentity, mul_inv_cancel, TorCondition.arithmeticActionEqEval]
  have z : ∀ {A ε}, isAlgebraicIff A = (N : ℚ) • ε → isAlgebraicIff (γ.1 * A * γ⁻¹.1) = (N : ℚ) • (algebraMapIffMul γ * ε * algebraMapIffMul γ⁻¹) := fun q => by
    rw [mulIdentity_7, mulIdentity_7, q, mul_smul_comm, smul_mul_assoc]; rfl
  have i : algebraMapIffMul γ * algebraMapIffMul γ⁻¹ = 1 ∧ algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 := idealIdentityIdentity γ
  obtain ⟨t, p, s⟩ := hb P (bs P hP P hP) _ (algebraMapIffMul γ * δ * algebraMapIffMul γ⁻¹) (algebraMapIffMul γ * δ⁻¹ * algebraMapIffMul γ⁻¹) N _ _ r (u.2.le ⟨x, m, rfl⟩) ⟨MvPolynomialIsHomogeneousCondition.mul (MvPolynomialIsHomogeneousCondition.mul (idealIdentityIdentity_3 u) h.1) (idealIdentityIdentity_3 u'), fun y w =>
    (congrArg (· ∈ D.X) (e y)).mpr (u.2.le ⟨_, h.2 _ (u'.2.le ⟨y, w, rfl⟩), rfl⟩)⟩ (by
      rw [mul_assoc, ← mul_assoc (algebraMapIffMul γ⁻¹), ← mul_assoc (algebraMapIffMul γ⁻¹), i.2, one_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, i.1])
    inlInr_2 (z a) (z a') fun y w => by
      rw [e]
      exact ⟨fun q => (k' y).symm.trans (congrArg _ ((f _ (u'.2.le ⟨y, w, rfl⟩)).1 ((k _).symm.trans (congrArg _ q)))),
        fun q => by rw [q, k]; exact congrArg _ ((f x m).2 rfl)⟩
  refine ⟨γ⁻¹.1 *ᵥ t, ⟨trivial, fun v _ q => ?_⟩, le_of_eq_of_le (congrArg _ ?_) (s.trans (Int.ofNat_le.2
    (Nat.pow_le_pow_right (by omega) le_rfl)))⟩
  · have := MvPolynomialIsHomogeneousCondition.colIdentity (idealIdentityIdentity_3 (R := ℚ) u) v (algebraMapIffMul γ⁻¹ *ᵥ zeroLocusGt t)
    rw [mulVec_mulVec _ (idealIdentity ℚ γ) (algebraMapIffMul γ⁻¹), show idealIdentity ℚ γ * algebraMapIffMul γ⁻¹ = 1 from i.1, one_mulVec, show algebraMapIffMul γ⁻¹ *ᵥ zeroLocusGt t = _ from (TorCondition.castInProof _ t).symm,
      q, mulVec_zero] at this
    have w := p.2 _ trivial this.symm
    rw [← matrixIdentity_8, show matrixInProof_4 (idealIdentity ℚ γ) *ᵥ isAdicCompleteIdeal v = _ from congrFun (TorCondition.matrixEqArithmeticAction γ) _] at w
    exact (k _).symm.trans ((congrArg _ ((MvPolynomialIsHomogeneousCondition.colIdentity (idealIdentityIdentity_3 (R := ℝ) u) x (isAdicCompleteIdeal v)).trans w)).trans (mulVec_zero _))
  · conv_rhs => rw [← MvPolynomialIsHomogeneousCondition.isKillingDistinct u'.1 γ.inv_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
end PureShimura.SpecialClosureComplexity.CastIteTraceOneTheory
namespace PureShimura.SpecialClosureComplexity
open Matrix
theorem submoduleFactorialBound (S : EvenAevalIdentityValuationData) : PureShimuraBounds.NumberFieldFullCondition.ContainsSpecialLinearCardCondition_2 S := by
  rintro kroneckerMapEqTrace D submoduleInProof_30 totalDegreeEqElim ⟨c, _, hc⟩ pt
  have factorialBoundIdentity := totalDegreeEqElim.factorialBound
  have : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
  obtain ⟨b, _, hb⟩ := CastIteTraceOneTheory.existsSubMembershipArithmeticAction totalDegreeEqElim kroneckerMapEqTrace
  obtain ⟨y, k, η, hinImpl, hh, m, _, hm⟩ : ∃ y k, ∃ η : ℝ, (S.C D).subalgebraInProof k y ∧ (S.C D).DerivationMvPolynomialCondition k y η ∧
      ∃ m ≤ PureShimuraBounds.A 2 submoduleInProof_30, (Module.finrank ℚ k : ℝ) + η + 3 ≤ 2 ^ m :=
    let ⟨y, k, p, q, d⟩ := pt
    ⟨y, k, _, p, q, submoduleInProof_30 + submoduleInProof_30 + 3, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, by
      exact_mod_cast (Nat.add_le_add_right (Nat.add_le_add_right d submoduleInProof_30) 3).trans Nat.lt_two_pow_self.le⟩
  have hη : 0 ≤ η := hh.1
  have hA : 0 ≤ (Module.finrank ℚ k : ℝ) + η := by positivity
  refine ⟨(m + b) * c, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun x δ N hδ hN hx hfix => ?_⟩
  obtain ⟨t, hp, ht⟩ := hb x δ N hδ hN hx hfix
  have key := hc y k η ⊥ t x ((N + 2) ^ b) hinImpl hh ⟨TorCondition.submoduleMemBot hinImpl.1, fun _ _ _ => bot_le⟩
    ⟨by positivity, fun a => ⟨0, (Submodule.mem_bot ℚ).2 (funext fun i => by simp [zeroLocusGt]), fun z hz => by simp [(Submodule.mem_bot ℚ).1 hz]⟩⟩
    ⟨0, Submodule.zero_mem _, fun b' _ => by rw [cenEqTop]; exact Submodule.mem_sup_right Submodule.mem_top⟩
    ⟨hx, by rw [cenEqTop]; exact PureShimura.L.yMemSubmodule⟩ (by rw [cenEqTop]; exact hp) ht
  obtain ⟨k', -, hfin, hin', hh', -⟩ := key
  have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by have := N.cast_nonneg (α := ℝ); linarith
  have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ b := one_le_pow₀ hN2
  have h2 : (2 : ℝ) ^ m ≤ ((N : ℝ) + 2) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have hXLeMax : (Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ (m + b) := by
    push_cast
    rw [pow_add]
    nlinarith
  have hX : ((Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2) ^ c ≤ ((N : ℝ) + 2) ^ ((m + b) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hXLeMax c
  refine ⟨k', hin', ?_, ?_⟩
  · have := hfin.trans hX
    exact_mod_cast this
  · obtain ⟨-, s, hs, hs'⟩ := hh'
    refine ⟨by positivity, s, hs, fun i => ⟨(hs' i).1, (hs' i).2.1, fun σ => ((hs' i).2.2 σ).trans (Real.exp_le_exp.2 ?_)⟩⟩
    push_cast at hX ⊢
    exact hX
end PureShimura.SpecialClosureComplexity
