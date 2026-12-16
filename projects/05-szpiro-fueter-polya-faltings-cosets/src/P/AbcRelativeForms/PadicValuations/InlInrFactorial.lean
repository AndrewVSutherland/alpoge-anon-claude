module
public import P.AbcRelativeForms.PadicValuations.ArithmeticSubmoduleMatrixCondition
public import P.AbcRelativeForms.PadicValuations.ValuationIdentityCastPos

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic Arithmetic.WittVectorMethod.Core NumberField IsDedekindDomain

namespace PowMulCommNoConfusionTheory
variable {L : Type} [Field L] [NumberField L] {w : PrImpl L} {q : ℕ}

theorem mulEqAdd_21 (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) : pMemIdeal w q (y * y') = pMemIdeal w q y + pMemIdeal w q y' :=
  (BlowupSubstitution.valuationIdentityCastPos L w q hw).2.1 y y' hy hy'

theorem subIdentity_171 (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) : pMemIdeal w q (y / y') = pMemIdeal w q y - pMemIdeal w q y' := by
  rw [eq_sub_iff_add_eq, ← mulEqAdd_21 hw (div_ne_zero hy hy') hy', div_mul_cancel₀ _ hy']

theorem subNonnegSubIdentityLe (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) (h : w.valuation L y ≤ w.valuation L y') :
    pMemIdeal w q y' ≤ pMemIdeal w q y := by
  rw [← sub_nonneg, ← subIdentity_171 hw hy hy', ← ((BlowupSubstitution.valuationIdentityCastPos L w q hw).2.2 _ (div_ne_zero hy hy')).1, map_div₀]
  exact div_le_one_of_le₀ h zero_le

theorem prodEqSum_7 (hw : Over w q) {ι : Type} (s : Finset ι) {y : ι → L} (hy : ∀ i, y i ≠ 0) :
    pMemIdeal w q (∏ i ∈ s, y i) = ∑ i ∈ s, pMemIdeal w q (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ((BlowupSubstitution.valuationIdentityCastPos L w q hw).2.2 1 one_ne_zero).2.1 (map_one _)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mulEqAdd_21 hw (hy a) (Finset.prod_ne_zero_iff.2 fun i _ => hy i), ih]

theorem factorialEqZero_2 (hw : Over w q) {d : ℕ} (hd : d < q) : pMemIdeal w q (d.factorial : L) = 0 := by
  rw [pMemIdeal, BlowupSubstitution.valuationIdentityEqZero hw fun h => (hw.1.dvd_factorial.1 h).not_gt hd]
  simp

omit [NumberField L] in
theorem matrixIdentity_1059 {s : ℕ} (c : Fin s → L) (r : Fin s → Fin s → L) :
    (Matrix.of fun a => c a • r a).det = (∏ a, c a) * (Matrix.of r).det := Matrix.det_mul_column c (Matrix.of r)

omit [NumberField L] in
theorem finCasesSubNeZeroNe {y : L} (h : y ≠ 0 ∧ y ≠ 1) (u : Fin 3) : arithmeticSubmoduleMatrix_2 u y ≠ 0 ∧ arithmeticSubmoduleMatrix_5 u y ≠ 0 := by
  fin_cases u <;> simp [arithmeticSubmoduleMatrix_2, arithmeticSubmoduleMatrix_5, h.1, sub_ne_zero, h.2.symm]

theorem finCasesEq_3 (γ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : arithmeticSubmoduleMatrix_2 u (γ y) = γ (arithmeticSubmoduleMatrix_2 u y) := by
  fin_cases u <;> simp [arithmeticSubmoduleMatrix_2]

theorem existsSubmoduleAnalyticAt {d : ℕ} {ζ : L} {x : Fin d → L} {γ : L ≃ₐ[ℚ] L} {π : Equiv.Perm (Fin d)} (h : SubmoduleCondition_5 ζ x γ π) (i : Fin d)
    (j : ℕ) : x ((π ^ j) i) = (γ ^ j) (x i) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, AlgEquiv.mul_apply, ← ih, h.2]

theorem valuationIdentity_122 {γ : L ≃ₐ[ℚ] L} (h : ∀ y, w.valuation L (γ y) = w.valuation L y) (j : ℕ) (y : L) :
    w.valuation L ((γ ^ j) y) = w.valuation L y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, h, ih]

end PowMulCommNoConfusionTheory
open PowMulCommNoConfusionTheory

theorem inlInrFactorial : ArithmeticSubmoduleMatrixCondition_32 := by
  classical
  intro spanCondition_9 primInProof_3 xRepInProof_5 interInProof_4 isWeightedHomogeneous_34 memStabilizerIff L _ _ _ d s ζ x g A w q γ π e hgen hw hd hγ hact he hdetImpl
  choose u hu1 hu2 hu3 using fun a => isWeightedHomogeneous_34 L w q (x (A a)) (hgen.ne _).1 (hgen.ne _).2 hw
  have inlInr_2 : (d.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have valueNeZero_48 := fun a => finCasesSubNeZeroNe (hgen.ne (A a)) (u a)
  have hsum : (Matrix.of fun a => ∑ k, (arithmeticSubmoduleMatrix_18 π (u a) (A a) k).evalLeUniv ζ x g).det =
      (∏ a, (d.factorial : L) * arithmeticSubmoduleMatrix_5 (u a) (x (A a))) * (Matrix.of fun a => g (A a)).det := by
    simp only [fun a => (primInProof_3 L ζ x g π (u a) (A a) hgen.prim).2, smul_smul]
    exact matrixIdentity_1059 _ _
  have p0 : ∀ a, (d.factorial : L) * arithmeticSubmoduleMatrix_5 (u a) (x (A a)) ≠ 0 := fun a => mul_ne_zero inlInr_2 (valueNeZero_48 a).2
  have P0 := Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => p0 a
  obtain ⟨κ, hG, hvImpl⟩ := interInProof_4 L w (fun a k => (arithmeticSubmoduleMatrix_18 π (u a) (A a) k).evalLeUniv ζ x g) (hsum ▸ mul_ne_zero P0 hdetImpl)
  set H : Fin s → PermEquivPermData d := fun a => arithmeticSubmoduleMatrix_18 π (u a) (A a) (κ a) with hH
  have b0Impl : ∀ a, (H a).algebraMapIdentity ζ x ≠ 0 := fun a => hgen.hValueNeZero_9 _ fun h =>
    hG (Matrix.det_eq_zero_of_row_eq_zero a fun j => congrFun h j)
  have tendstoGtAtTop : ∀ a, (d.factorial : L) / (H a).algebraMapIdentity ζ x ≠ 0 := fun a => div_ne_zero inlInr_2 (b0Impl a)
  have intermediateFieldFrame := Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => tendstoGtAtTop a
  have hjacImpl : matrixDependent ζ x g H = (∏ a, (d.factorial : L) / (H a).algebraMapIdentity ζ x) * (Matrix.of fun a => (H a).evalLeUniv ζ x g).det :=
    matrixIdentity_1059 _ _
  refine ⟨H, fun a => ⟨rfl, fun h => Bool.noConfusion h⟩, hjacImpl ▸ mul_ne_zero intermediateFieldFrame hG, ?_⟩
  have h1 := subNonnegSubIdentityLe hw (hsum ▸ mul_ne_zero P0 hdetImpl) hG hvImpl
  rw [hsum, mulEqAdd_21 hw P0 hdetImpl, prodEqSum_7 hw _ p0] at h1
  rw [hjacImpl, mulEqAdd_21 hw intermediateFieldFrame hG, prodEqSum_7 hw _ tendstoGtAtTop]
  simp only [fun a => mulEqAdd_21 hw inlInr_2 (valueNeZero_48 a).2, fun a => subIdentity_171 hw inlInr_2 (b0Impl a), factorialEqZero_2 hw hd, zero_add, zero_sub,
    Finset.sum_neg_distrib, hu2] at h1 ⊢
  have fixedFieldMemIcc : ∀ a j, w.valuation L (arithmeticSubmoduleMatrix_2 (u a) (x ((π ^ j) (A a)))) = w.valuation L (arithmeticSubmoduleMatrix_2 (u a) (x (A a))) :=
    fun a j => by rw [existsSubmoduleAnalyticAt hact, finCasesEq_3, valuationIdentity_122 (spanCondition_9 L w γ hγ.1)]
  have hValuationIdentity_112 : w.valuation L ζ ≤ 1 :=
    (pow_le_one_iff d.factorial_ne_zero).1 (by rw [← map_pow, hgen.prim.pow_eq_one, map_one])
  have vb : ∀ a, w.valuation L ((H a).algebraMapIdentity ζ x) ≤ w.valuation L (arithmeticSubmoduleMatrix_2 (u a) (x (A a))) := fun a => by
    simp only [hH, PermEquivPermData.algebraMapIdentity, arithmeticSubmoduleMatrix_18, Bool.false_eq_true, ite_false, add_zero]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul, map_pow, fixedFieldMemIcc]
    exact mul_le_of_le_one_left' (pow_le_one' hValuationIdentity_112 _)
  have e1 : ∀ a, 1 / (e (A a) : ℝ) ≤ 1 := fun a =>
    (div_le_one (Nat.cast_pos.2 (he _).1)).2 (Nat.one_le_cast.2 (he _).1)
  set evalNeTop : Fin s → ℝ := fun a => pMemIdeal w q ((H a).algebraMapIdentity ζ x) - pMemIdeal w q (arithmeticSubmoduleMatrix_2 (u a) (x (A a))) +
    if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then 1 - 1 / (e (A a) : ℝ) else 1 with hUnpairPairIdentity
  have s0 : ∀ a, 0 ≤ evalNeTop a := fun a => by
    refine add_nonneg (sub_nonneg.2 (subNonnegSubIdentityLe hw (b0Impl a) (valueNeZero_48 a).1 (vb a))) ?_
    split_ifs
    exacts [sub_nonneg.2 (e1 a), zero_le_one]
  have s1 : ∀ a, w.valuation L ((H a).algebraMapIdentity ζ x) ≠ 1 → 1 ≤ evalNeTop a := fun a ha => by
    have low := subNonnegSubIdentityLe hw (b0Impl a) (valueNeZero_48 a).1 (vb a)
    simp only [hUnpairPairIdentity]
    split_ifs with hc
    · rw [hu3 a hc] at low ⊢
      obtain ⟨mulEqDiagonal_2, factorialBound⟩ := xRepInProof_5 memStabilizerIff L ζ x w q γ π (u a) (A a) (κ a) (e (A a)) hgen.prim hact
      suffices 1 / (e (A a) : ℝ) ≤ pMemIdeal w q ((H a).algebraMapIdentity ζ x) by linarith
      by_cases hk : (κ a : ℕ) = 0
      · rw [hk, pow_zero, one_mul] at mulEqDiagonal_2
        have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H a).algebraMapIdentity ζ x) := mulEqDiagonal_2
        obtain ⟨n, hn⟩ := memStabilizerIff L w q _ hw fun h hh => (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
        have pos : 0 < pMemIdeal w q ((H a).algebraMapIdentity ζ x) :=
          low.lt_of_ne fun h => ha (((BlowupSubstitution.valuationIdentityCastPos L w q hw).2.2 _ (b0Impl a)).2.2 h.symm)
        rw [hn] at pos ⊢
        exact (e1 a).trans (by exact_mod_cast pos)
      · refine factorialBound hw hd hγ hk (he _).1 (fun j => ?_) (fun j => (fixedFieldMemIcc a j).trans_le (hu1 a)) (b0Impl a)
        rw [existsSubmoduleAnalyticAt hact, ← AlgEquiv.mul_apply, pow_mul_comm, AlgEquiv.mul_apply, (he _).2]
    · linarith
  have key : valuationInProof_6 ζ x w H ≤ ∑ a, evalNeTop a := by
    rw [valuationInProof_6]
    split_ifs with hallImpl
    · exact Finset.sum_nonneg fun a _ => s0 a
    · obtain ⟨a, ha⟩ := not_forall.1 hallImpl
      exact (s1 a ha).trans (Finset.single_le_sum (fun a _ => s0 a) (Finset.mem_univ a))
  simp only [hUnpairPairIdentity, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key ⊢
  linarith

end Arithmetic.WittVectorMethod.NumberFieldSide
