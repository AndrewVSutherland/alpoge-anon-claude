module
public import P.SmallPlaneModels.BranchClasses.AevalMonomialCoeff
public import P.SmallPlaneModels.BranchClasses.FinInf
public import P.SmallPlaneModels.BranchClasses.ValuationSubring2
public import P.SmallPlaneModels.BranchClasses.ValuationSubringCondition

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {φ k : Type} [Field k] [IsAlgClosed k]

def PivotLineConeClassesData.singleInl (c : PivotLineConeClassesData s φ) (p : ℕ) (f : φ) (l : Fin (branchInProof s.σ.g 4)) {m : ℕ}
    (τ : Fin m → Fin (branchInProof s.σ.g 4)) (i : BranchCarrier s.σ.g) : BranchCarrierCarrier s.σ.g → ℕ :=
  ∑ n, Pi.single (s.inlTwoLe (τ n)) 1 + Pi.single (.inl i) 1 + Pi.single (.inr true) (p - 1) +
    fun j => p * c.eeInProof f l j

theorem PivotLineConeClassesData.singleInlLeCard (c : PivotLineConeClassesData s φ) (p : ℕ) (f : φ) (l : Fin (branchInProof s.σ.g 4)) {m : ℕ}
    (τ : Fin m → Fin (branchInProof s.σ.g 4)) (i : BranchCarrier s.σ.g) :
    ∑ j, c.singleInl p f l τ i j ≤ m + 1 + p + p * (Fintype.card (BranchCarrierCarrier s.σ.g) * s.branchInProof_2) := by
  have hsingle : ∀ (a : BranchCarrierCarrier s.σ.g) (v : ℕ), ∑ j, (Pi.single a v : BranchCarrierCarrier s.σ.g → ℕ) j = v :=
    fun a v => by simp [Pi.single_apply]
  have hInjectiveEqBy : ∑ j, p * (c.eeInProof f l j : ℕ) ≤ p * (Fintype.card (BranchCarrierCarrier s.σ.g) * s.branchInProof_2) := by
    rw [← Finset.mul_sum]
    refine Nat.mul_le_mul_left _ ((Finset.sum_le_sum fun j _ => (c.eeInProof f l j).isLt.le).trans ?_)
    simp
  simp only [PivotLineConeClassesData.singleInl, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp only [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have : p - 1 ≤ p := Nat.sub_le p 1
  linarith

private theorem powIdentity_21 {ι M : Type} [Fintype ι] [DecidableEq ι] [CommMonoid M] (u : ι → M) (a : ι)
    (n : ℕ) : ∏ j, u j ^ (Pi.single a n : ι → ℕ) j = u a ^ n := by
  simp [Pi.single_apply, pow_ite]

omit [IsAlgClosed k] in
private theorem traceEqAlgebraMap_2 {K : Type} [Field K] [Algebra k K] {T w : K} {Q : k[X]}
    (hQ : Algebra.trace k⟮T⟯ K w = aeval (AdjoinSimple.gen k T) Q) (a : k) :
    Algebra.trace k⟮T⟯ K (algebraMap k K a * w) = aeval (AdjoinSimple.gen k T) (a • Q) := by
  rw [← Algebra.smul_def, LinearMap.map_smul_of_tower, hQ, map_smul]

namespace BaseClassesClassesData

variable (t : BaseClassesClassesData s φ k) (c : PivotLineConeClassesData s φ) (C : NumberFieldMvPolynomialCondition t.base.core)

abbrev baseTwoLe (a : Fin (branchInProof s.σ.g 4)) : C.K :=
  t.base.chartSizeCore C ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩

def valuationSubringInProof_43 (f : φ) : valuationSubringInProof k C.K → C.K :=
  ∑ l, (t.base.hSizeLeN * t.base.computableGt_4 ^ (8 * c.ε f) * t.M f l) •
    valuationSubringInProof_71 k C.ξ 4 (t.base.functionFieldInProof_4 C (c.line f l))
      (t.base.inlInr_31 C (c.line f l) ^ 4 *
        ∏ j, t.base.jumpInProof C (t.classes.scale f) (c.line f l) j ^ (c.eeInProof f l j : ℕ)) (c.index f l)

variable {t c} (h : t.LeadingDenominatorCondition c)
include h

omit [IsAlgClosed k] in
private theorem LeadingDenominatorCondition.baseNeZero : t.base.computableGt_4 ≠ 0 :=
  right_ne_zero_of_mul_eq_one h.base.hComputableGtEqOne

omit [IsAlgClosed k] in
private theorem LeadingDenominatorCondition.baseEqOne (n : ℕ) : t.base.q ^ n * t.base.computableGt_4 ^ n = 1 := by
  rw [← mul_pow, h.base.hComputableGtEqOne, one_pow]

omit [IsAlgClosed k] in
private theorem LeadingDenominatorCondition.classesNeZero (f : φ) (a : Fin (branchInProof s.σ.g 4)) :
    t.classes.scale f (s.inlTwoLe a) ≠ 0 := fun h0 =>
  pow_ne_zero (8 * c.ε f) h.baseNeZero (by rw [← h.hClassesEqBase f a, h0, mul_zero])

private theorem LeadingDenominatorCondition.baseEqClasses (f : φ) (l a : Fin (branchInProof s.σ.g 4)) :
    valuationSubringInProof_13 k C.ξ (t.baseTwoLe C a • valuationSubringInProof_71 k C.ξ 4 (t.base.functionFieldInProof_4 C (c.line f l))
      (t.base.inlInr_31 C (c.line f l) ^ 4 *
        ∏ j, t.base.jumpInProof C (t.classes.scale f) (c.line f l) j ^ (c.eeInProof f l j : ℕ)) (c.index f l)) =
      (t.classes.scale f (s.inlTwoLe a))⁻¹ *
        ((t.classes.table f (c.line f l)).τ (c.contDiffEqFderiv f l a)).coeff (c.index f l) := by
  set η := c.line f l
  set sc := t.classes.scale f
  set u := t.base.jumpInProof C sc η
  set T := t.base.functionFieldInProof_4 C η
  set μ := t.base.inlInr_31 C η
  have hx := t.base.chartMonic_2 C
  have hT : CoeffSubfieldCondition k T := h.base.functionFieldInProof_8 C η
  have hD : derivationRatFunc k C.ξ T ≠ 0 := (iffMulIdentityOneIdentity hx).1 hT
  have hscImpl := h.classesNeZero f a
  have hu : u (s.inlTwoLe a) * derivationRatFunc k C.ξ T ^ 4 =
      algebraMap k C.K (sc (s.inlTwoLe a)) * t.baseTwoLe C a * μ ^ 4 :=
    h.base.jumpEqAlgebraMap C sc η _
  have hH : Algebra.trace k⟮T⟯ C.K (∏ j, u j ^ (c.contDiffEqFderiv f l a j : ℕ)) =
      aeval (AdjoinSimple.gen k T) ((t.classes.table f η).τ (c.contDiffEqFderiv f l a)) :=
    (h.base.functionFieldJump C (h.classes f η (c.coneInProof_12 f l))).trace (c.contDiffEqFderiv f l a)
  have hprodImpl : ∏ j, u j ^ (c.contDiffEqFderiv f l a j : ℕ) = u (s.inlTwoLe a) * ∏ j, u j ^ (c.eeInProof f l j : ℕ) := by
    simp_rw [c.hAddIdentity_4, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, mul_comm]
  have he : t.baseTwoLe C a / derivationRatFunc k C.ξ T ^ 4 * (μ ^ 4 * ∏ j, u j ^ (c.eeInProof f l j : ℕ)) =
      algebraMap k C.K (sc (s.inlTwoLe a))⁻¹ * ∏ j, u j ^ (c.contDiffEqFderiv f l a j : ℕ) := by
    rw [hprodImpl, map_inv₀]
    have hScIdentity_6 : algebraMap k C.K (sc (s.inlTwoLe a)) ≠ 0 := (_root_.map_ne_zero _).2 hscImpl
    field_simp
    linear_combination (-(∏ j, u j ^ (c.eeInProof f l j : ℕ))) * hu
  rw [valuationSubringEqCoeff_5 hx hT (h' := t.baseTwoLe C a / derivationRatFunc k C.ξ T ^ 4)
    (div_mul_cancel₀ _ (pow_ne_zero _ hD)).symm (by rw [he]; exact traceEqAlgebraMap_2 hH _),
    coeff_smul, smul_eq_mul]

theorem LeadingDenominatorCondition.pivotIdentity_2 (f : φ) :
    ValuationSubringCondition_11 k C.ξ (t.baseTwoLe C) (fun a => if a = c.pivot then 1 else 0) (t.valuationSubringInProof_43 c C f) := by
  have hx := t.base.chartMonic_2 C
  refine ⟨Submodule.sum_mem _ fun l _ => smulMemMem_2 (valuationSubringMembership_6 _ _ _ _ _) _, fun a => ?_⟩
  rw [BaseClassesClassesData.valuationSubringInProof_43, valuationSubringIdentity_22 hx (fun l => valuationSubringMembership_6 _ _ _ _ _)]
  simp_rw [h.baseEqClasses C f]
  have hscImpl := h.classesNeZero f a
  have e : ∀ l, t.base.hSizeLeN * t.base.computableGt_4 ^ (8 * c.ε f) * t.M f l *
      ((t.classes.scale f (s.inlTwoLe a))⁻¹ *
        ((t.classes.table f (c.line f l)).τ (c.contDiffEqFderiv f l a)).coeff (c.index f l)) =
      t.base.hSizeLeN * t.base.computableGt_4 ^ (8 * c.ε f) * (t.classes.scale f (s.inlTwoLe a))⁻¹ *
        (t.M f l * ((t.classes.table f (c.line f l)).τ (c.contDiffEqFderiv f l a)).coeff (c.index f l)) := fun l => by ring
  simp_rw [e]
  rw [← Finset.mul_sum, h.dual f a]
  split_ifs
  · calc _ = (t.base.U * t.base.hSizeLeN) * (t.base.q ^ (8 * c.ε f) * t.base.computableGt_4 ^ (8 * c.ε f)) *
          (t.classes.scale f (s.inlTwoLe a) * (t.classes.scale f (s.inlTwoLe a))⁻¹) := by ring
      _ = 1 := by rw [h.base.hMulEqOne, h.baseEqOne, mul_inv_cancel₀ hscImpl, one_mul, one_mul]
  · rw [mul_zero]

private theorem LeadingDenominatorCondition.baseIdentity_10 {p : ℕ} [Fact p.Prime] [CharP k p] (f : φ)
    (l : Fin (branchInProof s.σ.g 4)) {m : ℕ} (τ : Fin m → Fin (branchInProof s.σ.g 4)) (i : BranchCarrier s.σ.g)
    (hi : 6 ≤ i.1.1) (hi' : i.1.1 ≤ 9) (hm : 4 * m + i.1.1 + p = p * 4 + 1) {Q : k[X]}
    (hQ : Algebra.trace k⟮t.base.functionFieldInProof_4 C (c.line f l)⟯ C.K
        (∏ j, t.base.jumpInProof C (t.classes.scale f) (c.line f l) j ^ c.singleInl p f l τ i j) =
      aeval (AdjoinSimple.gen k (t.base.functionFieldInProof_4 C (c.line f l))) Q) :
    valuationSubringInProof_13 k C.ξ (((∏ n, t.baseTwoLe C (τ n)) * t.base.chartSizeCore C i) •
        valuationSubringInProof_71 k C.ξ 4 (t.base.functionFieldInProof_4 C (c.line f l))
          (t.base.inlInr_31 C (c.line f l) ^ 4 *
            ∏ j, t.base.jumpInProof C (t.classes.scale f) (c.line f l) j ^ (c.eeInProof f l j : ℕ)) (c.index f l) ^ p) =
      (∏ n, t.θ f (τ n)) * ((t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) *
        Q.coeff (p * (c.index f l + 1) - 1) := by
  set η := c.line f l
  set sc := t.classes.scale f
  set u := t.base.jumpInProof C sc η
  set T := t.base.functionFieldInProof_4 C η
  set μ := t.base.inlInr_31 C η
  set E := ∏ j, u j ^ (c.eeInProof f l j : ℕ)
  set a := algebraMap k C.K
  have hx := t.base.chartMonic_2 C
  have hT : CoeffSubfieldCondition k T := h.base.functionFieldInProof_8 C η
  have hD : derivationRatFunc k C.ξ T ≠ 0 := (iffMulIdentityOneIdentity hx).1 hT
  have hμ0 : μ ≠ 0 := h.base.inlInrNeZero C η
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have cardBaseChange : ∀ b, t.baseTwoLe C b * μ ^ 4 =
      a (t.θ f b * t.base.q ^ (8 * c.ε f)) * u (s.inlTwoLe b) * derivationRatFunc k C.ξ T ^ 4 := by
    intro b
    have hb : u (s.inlTwoLe b) * derivationRatFunc k C.ξ T ^ 4 = a (sc (s.inlTwoLe b)) * t.baseTwoLe C b * μ ^ 4 :=
      h.base.jumpEqAlgebraMap C sc η _
    have key : t.θ f b * t.base.q ^ (8 * c.ε f) * sc (s.inlTwoLe b) = 1 := by
      have h2 : t.θ f b * sc (s.inlTwoLe b) = t.base.computableGt_4 ^ (8 * c.ε f) := h.hClassesEqBase f b
      rw [mul_right_comm, h2, mul_comm, h.baseEqOne]
    calc t.baseTwoLe C b * μ ^ 4 =
          a (t.θ f b * t.base.q ^ (8 * c.ε f) * sc (s.inlTwoLe b)) * t.baseTwoLe C b * μ ^ 4 := by
          rw [key, map_one, one_mul]
      _ = a (t.θ f b * t.base.q ^ (8 * c.ε f)) * (a (sc (s.inlTwoLe b)) * t.baseTwoLe C b * μ ^ 4) := by
          rw [map_mul]; ring
      _ = _ := by rw [← hb]; ring
  have haux : t.base.chartSizeCore C i * μ ^ i.1.1 =
      a (t.base.q ^ (c.A * c.ε f)) * u (.inl i) * derivationRatFunc k C.ξ T ^ i.1.1 := by
    have hb : u (.inl i) * derivationRatFunc k C.ξ T ^ i.1.1 = a (sc (.inl i)) * t.base.chartSizeCore C i * μ ^ i.1.1 :=
      h.base.jumpEqAlgebraMap C sc η i
    have key : t.base.q ^ (c.A * c.ε f) * sc (.inl i) = 1 := by
      have h2 : sc (.inl i) = t.base.computableGt_4 ^ (c.A * c.ε f) := h.hLe_32 f i hi hi'
      rw [h2, h.baseEqOne]
    calc t.base.chartSizeCore C i * μ ^ i.1.1 =
          a (t.base.q ^ (c.A * c.ε f) * sc (.inl i)) * t.base.chartSizeCore C i * μ ^ i.1.1 := by
          rw [key, map_one, one_mul]
      _ = a (t.base.q ^ (c.A * c.ε f)) * (a (sc (.inl i)) * t.base.chartSizeCore C i * μ ^ i.1.1) := by
          rw [map_mul]; ring
      _ = _ := by rw [← hb]; ring
  have hprodImpl : (∏ n, t.baseTwoLe C (τ n)) * μ ^ (4 * m) =
      a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) * (∏ n, u (s.inlTwoLe (τ n))) *
        derivationRatFunc k C.ξ T ^ (4 * m) := by
    have e : ∀ z : C.K, z ^ (4 * m) = ∏ _n : Fin m, z ^ 4 := fun z => by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have eq : (t.base.q ^ (8 * c.ε f)) ^ m = ∏ _n : Fin m, t.base.q ^ (8 * c.ε f) := by simp
    rw [e, e, eq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, map_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun n _ => by rw [cardBaseChange, map_mul]
  have hmuImpl : u (.inr true) = μ := by
    have h1 : u (.inr true) = a (sc (.inr true)) * μ := t.base.jumpEqAlgebraMap_2 C sc η
    have h2 : sc (.inr true) = 1 := h.hClassesEqOne f
    rw [h1, h2, map_one, one_mul]
  have hW : ∏ j, u j ^ c.singleInl p f l τ i j =
      (∏ n, u (s.inlTwoLe (τ n))) * u (.inl i) * μ ^ (p - 1) * E ^ p := by
    simp only [PivotLineConeClassesData.singleInl, Pi.add_apply, pow_add, Finset.prod_mul_distrib, Finset.sum_apply]
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm]
    simp_rw [powIdentity_21, pow_one, hmuImpl, pow_mul', Finset.prod_pow]
    rfl
  have hmainImpl : (∏ n, t.baseTwoLe C (τ n)) * t.base.chartSizeCore C i * (μ ^ 4 * E) ^ p =
      a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) * a (t.base.q ^ (c.A * c.ε f)) *
        (∏ j, u j ^ c.singleInl p f l τ i j) * derivationRatFunc k C.ξ T ^ (4 * m + i.1.1) := by
    apply mul_right_cancel₀ (pow_ne_zero (4 * m + i.1.1) hμ0)
    have hμp : (μ ^ 4) ^ p = μ ^ (p - 1) * μ ^ (4 * m + i.1.1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have mulBoundInProof_3 : ∀ z : C.K, z ^ (4 * m + i.1.1) = z ^ (4 * m) * z ^ i.1.1 := fun z => pow_add _ _ _
    rw [hW, mul_pow, hμp, mulBoundInProof_3 μ, mulBoundInProof_3 (derivationRatFunc k C.ξ T)]
    linear_combination (μ ^ (p - 1) * E ^ p * μ ^ (4 * m) * μ ^ i.1.1 * t.base.chartSizeCore C i * μ ^ i.1.1) *
        hprodImpl +
      (μ ^ (p - 1) * E ^ p * μ ^ (4 * m) * μ ^ i.1.1 * a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) *
        (∏ n, u (s.inlTwoLe (τ n))) * derivationRatFunc k C.ξ T ^ (4 * m)) * haux
  have hQ' : Algebra.trace k⟮T⟯ C.K ((∏ n, t.baseTwoLe C (τ n)) * t.base.chartSizeCore C i /
      derivationRatFunc k C.ξ T ^ (4 * m + i.1.1) * (μ ^ 4 * E) ^ p) =
      aeval (AdjoinSimple.gen k T)
        (((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) • Q) := by
    rw [div_mul_eq_mul_div, hmainImpl, mul_div_cancel_right₀ _ (pow_ne_zero _ hD), ← map_mul]
    exact traceEqAlgebraMap_2 hQ _
  rw [valuationSubringEqCoeff p hx hT hm (div_mul_cancel₀ _ (pow_ne_zero _ hD)).symm hQ', coeff_smul,
    smul_eq_mul]
  ring

theorem LeadingDenominatorCondition.baseEqFinInf {p : ℕ} [Fact p.Prime] [CharP k p] (f : φ) {m r : ℕ}
    (τ : Fin m → Fin (branchInProof s.σ.g 4)) (i : BranchCarrier s.σ.g) (hi : 6 ≤ i.1.1) (hi' : i.1.1 ≤ 9)
    (hm : 4 * m + i.1.1 + p = p * 4 + 1) (hr : 8 * p = 8 * m + c.A + p + r)
    {Q : Fin (branchInProof s.σ.g 4) → k[X]}
    (hQ : ∀ l, Algebra.trace k⟮t.base.functionFieldInProof_4 C (c.line f l)⟯ C.K
        (∏ j, t.base.jumpInProof C (t.classes.scale f) (c.line f l) j ^ c.singleInl p f l τ i j) =
      aeval (AdjoinSimple.gen k (t.base.functionFieldInProof_4 C (c.line f l))) (Q l)) :
    valuationSubringInProof_13 k C.ξ (((∏ n, t.baseTwoLe C (τ n)) * t.base.chartSizeCore C i) • t.valuationSubringInProof_43 c C f ^ p) =
      t.finInf c f ^ p * ((t.base.computableGt_4 ^ c.ε f) ^ r * (∏ n, t.θ f (τ n)) *
        ∑ l, t.M f l ^ p * (Q l).coeff (p * (c.index f l + 1) - 1)) := by
  have hx := t.base.chartMonic_2 C
  have key : (t.base.computableGt_4 ^ (8 * c.ε f)) ^ p * ((t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) =
      (t.base.computableGt_4 ^ c.ε f) ^ p * (t.base.computableGt_4 ^ c.ε f) ^ r := by
    have e1 : (t.base.computableGt_4 ^ (8 * c.ε f)) ^ p =
        t.base.computableGt_4 ^ (c.ε f * (8 * m + c.A)) * ((t.base.computableGt_4 ^ c.ε f) ^ p * (t.base.computableGt_4 ^ c.ε f) ^ r) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      calc 8 * c.ε f * p = c.ε f * (8 * p) := by ring
        _ = _ := by rw [hr]; ring
    have e2 : (t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f) = t.base.q ^ (c.ε f * (8 * m + c.A)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e1, e2]
    linear_combination ((t.base.computableGt_4 ^ c.ε f) ^ p * (t.base.computableGt_4 ^ c.ε f) ^ r) *
      h.baseEqOne (c.ε f * (8 * m + c.A))
  rw [BaseClassesClassesData.valuationSubringInProof_43, valuationSubringIdentity_24 p hx (fun l => valuationSubringMembership_6 _ _ _ _ _), BaseClassesClassesData.finInf,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h.baseIdentity_10 C f l τ i hi hi' hm (hQ l)]
  linear_combination (t.base.hSizeLeN ^ p * t.M f l ^ p * (∏ n, t.θ f (τ n)) *
    (Q l).coeff (p * (c.index f l + 1) - 1)) * key

end BaseClassesClassesData

end Arithmetic.CurveReduction
