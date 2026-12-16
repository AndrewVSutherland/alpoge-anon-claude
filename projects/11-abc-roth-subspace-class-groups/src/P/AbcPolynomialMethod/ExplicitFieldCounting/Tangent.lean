import P.AbcPolynomialMethod.ExplicitFieldCounting.ExpConditionCondition

noncomputable section
open scoped Classical

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants.MvPolynomialUnivCondition_4
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory MvPolynomial Arithmetic.V.EffectiveForm

variable {ι : Type} [Fintype ι]

theorem pderivEqPolynomial {κ : Type} (φ : ι → MvPolynomial κ ℤ) (p : MvPolynomial ι ℤ) (j : κ) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (bind₁ φ), ite_mul,
      Finset.sum_ite_eq]

omit [Fintype ι] in
theorem aevalIdentity_52 {κ : Type} (φ : ι → MvPolynomial κ ℤ) (x : κ → ℚ) (p : MvPolynomial ι ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem aevalIdentity_202 {κ : Type} (x : κ → ℚ) (j m : κ) :
    aeval x (pderiv m (X j : MvPolynomial κ ℤ)) = if m = j then 1 else 0 := by
  by_cases h : m = j
  · subst h; simp
  · simp [pderiv_X_of_ne (Ne.symm h), h]

theorem aevalIdentity_866 {κ : Type} (x : κ → ℚ) (j m : κ) (c : ℤ) :
    aeval x (pderiv m (X j + C c : MvPolynomial κ ℤ)) = if m = j then 1 else 0 := by
  rw [map_add, pderiv_C, add_zero, aevalIdentity_202]

theorem aevalIdentity_152 {κ : Type} [Fintype κ] (x u : κ → ℚ) (j : κ) :
    ∑ m, u m * aeval x (pderiv m (X j : MvPolynomial κ ℤ)) = u j := by
  simp only [aevalIdentity_202, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

theorem aevalIdentity_723 {κ : Type} [Fintype κ] (x u : κ → ℚ) (j : κ) (c : ℤ) :
    ∑ m, u m * aeval x (pderiv m (X j + C c : MvPolynomial κ ℤ)) = u j := by
  simp only [aevalIdentity_866, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

theorem aevalIdentity_124 {κ : Type} [Fintype κ] (φ : ι → MvPolynomial κ ℤ) (x : κ → ℚ) (y : ι → ℚ)
    (coord : ι → κ) (hy : ∀ l, aeval x (φ l) = y l)
    (hφ : ∀ l m, aeval x (pderiv m (φ l)) = if m = coord l then 1 else 0) (u : κ → ℚ)
    (p : MvPolynomial ι ℤ) :
    ∑ m, u m * aeval x (pderiv m (aeval φ p)) = filterInProof_3 y (u ∘ coord) p := by
  have hvalImpl : ∀ q, aeval x (aeval φ q) = aeval y q := fun q => by
    rw [aevalIdentity_52]; simp only [hy]
  simp only [pderivEqPolynomial, map_sum, map_mul, hvalImpl, hφ, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, filterInProof_3, Function.comp_apply]

theorem mvPolynomialLeSupportCoeff_12 {κ : Type} (j : κ) (c : ℤ) :
    (X j + C c : MvPolynomial κ ℤ).totalDegree ≤ 1 ∧ supportCoeff (X j + C c : MvPolynomial κ ℤ) ≤
        1 + c.natAbs := by
  constructor
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_C]; omega
  · refine (supportCoeffBound_3 _ _).trans ?_
    have h1 : (X j : MvPolynomial κ ℤ) = monomial (Finsupp.single j 1) 1 := rfl
    rw [h1, C_apply, supportCoeffLeNatAbs, supportCoeffLeNatAbs]
    simp

theorem mvPolynomialInProof_78 {κ : Type} {N : ℕ} (hN : 2 ≤ N) (j : κ) : SharpInequalityReduction.MatrixDerivationCondition N 1 (X j : MvPolynomial κ
    ℤ) := by
  have h1 : (X j : MvPolynomial κ ℤ) = monomial (Finsupp.single j 1) 1 := rfl
  refine ⟨by rw [totalDegree_X], ?_⟩
  show supportCoeff (X j : MvPolynomial κ ℤ) ≤ _
  rw [h1, supportCoeffLeNatAbs]
  simp; omega

theorem totalDegreeEqDerivation {κ : Type} {N c : ℕ} (hN : 2 ≤ N) {P : MvPolynomial κ ℤ}
    (h : Bounded c P) :
    SharpInequalityReduction.MatrixDerivationCondition N c P :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_left hN c)⟩

section System
variable {Φ : Type} [Fintype Φ] {s : ℕ} (e : Fin s ↪ ι) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)

abbrev subalgebraMvPolynomial := {l : ι // l ∉ Set.range e}

abbrev IntermediateFieldSubmoduleRangeData := {i : Φ // aeval y (ξ i) ≠ 0}

abbrev VariantsImpl := subalgebraMvPolynomial e ⊕ Unit ⊕ IntermediateFieldSubmoduleRangeData y ξ

def shift (l : ι) : ℤ := if y l = 0 then 1 else 0

omit [Fintype ι] in
theorem shiftNeZero_2 (l : ι) : y l + shift y l ≠ 0 := by
  unfold shift; split_ifs with h <;> simp [h]

omit [Fintype ι] in
theorem shiftLeAdd_2 (l : ι) : (shift y l).natAbs ≤ 1 := by
  unfold shift; split_ifs <;> simp

theorem cardEqIdeal : Fintype.card ι = s + Fintype.card (subalgebraMvPolynomial e) := by
  have := Fintype.card_congr ((Equiv.sumCongr (Equiv.ofInjective e e.injective)
    (Equiv.refl (subalgebraMvPolynomial e))).trans (Equiv.sumCompl fun l => l ∈ Set.range e))
  rw [Fintype.card_sum, Fintype.card_fin] at this
  exact this.symm

variable {r : ℕ} (E : Fin r ≃ VariantsImpl e y ξ)

def coordImpl (l : ι) : Fin s ⊕ Fin r :=
  if h : l ∈ Set.range e then .inl ((Equiv.ofInjective e e.injective).symm ⟨l, h⟩) else .inr
      (E.symm (.inl ⟨l, h⟩))

omit [Fintype ι] [Fintype Φ] in
theorem coordEqInl_2 (a : Fin s) : coordImpl e y ξ E (e a) = .inl a := by
  have h : e a ∈ Set.range e := ⟨a, rfl⟩
  rw [coordImpl, dif_pos h]
  exact congrArg Sum.inl (Equiv.ofInjective_symm_apply e.injective a)

omit [Fintype ι] [Fintype Φ] in
theorem coordEqInr (l : subalgebraMvPolynomial e) : coordImpl e y ξ E l = .inr (E.symm (.inl l)) := by
  rw [coordImpl, dif_neg l.2]

def valueImpl : VariantsImpl e y ξ → ℚ
  | .inl l => y l + shift y l
  | .inr (.inl _) => 2
  | .inr (.inr i) => aeval y (ξ i)

def valuationIdentity_4 : Fin s ⊕ Fin r → ℚ := Sum.elim (fun a => y (e a)) fun k => valueImpl e y ξ (E k)

def subst (l : ι) : MvPolynomial (Fin s ⊕ Fin r) ℤ := X (coordImpl e y ξ E l) + C (-shift y l)

omit [Fintype ι] [Fintype Φ] in
theorem aevalIdentity_15 (hy : ∀ a, y (e a) ≠ 0) (l : ι) : aeval (valuationIdentity_4 e y ξ E) (subst e y ξ E l) =
    y l := by
  by_cases h : l ∈ Set.range e
  · obtain ⟨a, rfl⟩ := h
    simp [subst, coordEqInl_2, valuationIdentity_4, shift, hy a]
  · have := coordEqInr e y ξ E ⟨l, h⟩
    simp only at this
    simp [subst, this, valuationIdentity_4, valueImpl]

omit [Fintype ι] [Fintype Φ] in
theorem aevalIdentity_411 (hy : ∀ a, y (e a) ≠ 0) (P : MvPolynomial ι ℤ) :
    aeval (valuationIdentity_4 e y ξ E) (aeval (subst e y ξ E) P) = aeval y P := by
  rw [aevalIdentity_52]; simp only [aevalIdentity_15 e y ξ E hy]

omit [Fintype Φ] in
theorem aevalEqElim_2 (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (P : MvPolynomial ι ℤ) :
    ∑ m, u m * aeval (valuationIdentity_4 e y ξ E) (pderiv m (aeval (subst e y ξ E) P)) =
        filterInProof_3 y (u ∘ coordImpl e y ξ E) P :=
  aevalIdentity_124 _ _ _ _ (aevalIdentity_15 e y ξ E hy) (fun _ _ => aevalIdentity_866 _ _ _ _) u P

variable (ρ : ι → MvPolynomial ι ℤ)

def kerEqIdeal : VariantsImpl e y ξ → MvPolynomial (Fin s ⊕ Fin r) ℤ
  | .inl l => aeval (subst e y ξ E) (ρ l)
  | .inr (.inl u) => X (.inr (E.symm (.inr (.inl u)))) + C (-2)
  | .inr (.inr i) => X (.inr (E.symm (.inr (.inr i)))) - aeval (subst e y ξ E) (ξ i)

omit [Fintype Φ] in
theorem aevalEqFilter (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (l : subalgebraMvPolynomial e) :
    ∑ m, u m * aeval (valuationIdentity_4 e y ξ E) (pderiv m (kerEqIdeal e y ξ E ρ (.inl l))) =
      filterInProof_3 y (u ∘ coordImpl e y ξ E) (ρ l) :=
  aevalEqElim_2 e y ξ E hy u (ρ l)

omit [Fintype ι] [Fintype Φ] in
theorem aevalEqInr_5 (u : Fin s ⊕ Fin r → ℚ) (t : Unit) :
    ∑ m, u m * aeval (valuationIdentity_4 e y ξ E) (pderiv m (kerEqIdeal e y ξ E ρ (.inr (.inl t)))) =
      u (.inr (E.symm (.inr (.inl t)))) :=
  aevalIdentity_723 _ _ _ _

omit [Fintype Φ] in
theorem aevalEqInr_2 (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (i : IntermediateFieldSubmoduleRangeData y ξ) :
    ∑ m, u m * aeval (valuationIdentity_4 e y ξ E) (pderiv m (kerEqIdeal e y ξ E ρ (.inr (.inr i)))) =
      u (.inr (E.symm (.inr (.inr i)))) - filterInProof_3 y (u ∘ coordImpl e y ξ E) (ξ i) := by
  simp only [kerEqIdeal, map_sub, mul_sub, Finset.sum_sub_distrib, aevalIdentity_152,
      aevalEqElim_2 e y ξ E hy]

def toFunFilter (ρ : ι → MvPolynomial ι ℤ) : (ι → ℚ) →ₗ[ℚ] (Fin s → ℚ) × (subalgebraMvPolynomial e → ℚ) where
  toFun v := (fun a => v (e a), fun l => filterInProof_3 y v (ρ l))
  map_add' v w := by
    ext <;> simp [filterInProof_3, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext <;> simp [filterInProof_3, Finset.mul_sum, mul_assoc]

theorem injectiveInProof_172 {ρ : ι → MvPolynomial ι ℤ} (hT : AevalPderivCondition (Finset.univ.map e) ρ y) :
    Function.Injective (toFunFilter e y ρ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hvImpl
  refine hT.2 v (fun l hl => ?_) fun i hi => ?_
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hl
    have := congrFun (congrArg Prod.fst hvImpl) a
    simpa [toFunFilter] using this
  · have hi' : i ∉ Set.range e := fun ⟨a, ha⟩ => hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
    have := congrFun (congrArg Prod.snd hvImpl) ⟨i, hi'⟩
    simp only [toFunFilter, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_zero, Pi.zero_apply] at this
    exact this

theorem surjectiveInProof_54 {ρ : ι → MvPolynomial ι ℤ} (hT : AevalPderivCondition (Finset.univ.map e) ρ y) :
    Function.Surjective (toFunFilter e y ρ) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
      (injectiveInProof_172 e y hT)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, cardEqIdeal e]

theorem filterDistinct {ρ : ι → MvPolynomial ι ℤ} (hT : AevalPderivCondition (Finset.univ.map e) ρ y) :
    ∃ v : Fin s → ι → ℚ, (∀ a b, v a (e b) = if a = b then 1 else 0) ∧ ∀ a (l : subalgebraMvPolynomial e),
        filterInProof_3 y (v a) (ρ l) = 0 := by
  choose v hvImpl using fun a : Fin s => surjectiveInProof_54 e y hT
      ((fun b => if a = b then 1 else 0), 0)
  refine ⟨v, fun a b => ?_, fun a l => ?_⟩
  · have := congrFun (congrArg Prod.fst (hvImpl a)) b
    simpa [toFunFilter] using this
  · have := congrFun (congrArg Prod.snd (hvImpl a)) l
    simp only [toFunFilter, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    exact this

omit [Fintype ι] in
theorem linearIndependentInProof_2 {v : Fin s → ι → ℚ}
    (hvImpl : ∀ a b, v a (e b) = if a = b then 1 else 0) :
    LinearIndependent ℚ v := by
  refine LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ e) ?_
  convert (Pi.basisFun ℚ (Fin s)).linearIndependent using 1
  funext a b
  rw [Function.comp_apply, LinearMap.funLeft_apply, Pi.basisFun_apply]
  simp only [hvImpl]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

omit [Fintype Φ] in
theorem matrixNeZero_8 (hy : ∀ a, y (e a) ≠ 0) (hT : AevalPderivCondition (Finset.univ.map e) ρ y) :
    aeval (valuationIdentity_4 e y ξ E) (NumberFieldAbc.GrowthSteps.matrixDependent
        fun k => kerEqIdeal e y ξ E ρ (E k)) ≠ 0 := by
  rw [NumberFieldAbc.GrowthSteps.matrixDependent, AlgHom.map_det]
  intro hd
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  set u : Fin s ⊕ Fin r → ℚ := Sum.elim 0 w
  have mulLeAdd : ∀ q, ∑ m, u m * aeval (valuationIdentity_4 e y ξ E) (pderiv m (kerEqIdeal e y ξ E ρ q)) = 0 := by
    intro q
    have := congrFun hw (E.symm q)
    rw [Fintype.sum_sum_type]
    simpa [Matrix.mulVec, dotProduct, u, mul_comm] using this
  have hvImpl : u ∘ coordImpl e y ξ E = 0 := by
    refine hT.2 _ (fun l hl => ?_) fun i hi => ?_
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hl
      simp [coordEqInl_2, u]
    · have hi' : i ∉ Set.range e := fun ⟨a, ha⟩ =>
          hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
      have := mulLeAdd (.inl ⟨i, hi'⟩)
      rw [aevalEqFilter e y ξ E ρ hy] at this
      exact this
  apply hw0
  funext k
  obtain ⟨q, rfl⟩ := E.symm.surjective k
  rcases q with l | t | i
  · have := congrFun hvImpl l
    simpa [coordEqInr, u] using this
  · have := mulLeAdd (.inr (.inl t))
    rw [aevalEqInr_5] at this
    simpa [u] using this
  · have := mulLeAdd (.inr (.inr i))
    rw [aevalEqInr_2 e y ξ E ρ hy, hvImpl] at this
    simpa [filterInProof_3, u] using this

def variantsInProof_4 (v : Fin s → ι → ℚ) (a : Fin s) : VariantsImpl e y ξ → ℚ
  | .inl l => v a l
  | .inr (.inl _) => 0
  | .inr (.inr i) => filterInProof_3 y (v a) (ξ i)

def tangentImpl (v : Fin s → ι → ℚ) : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ :=
  Matrix.of fun a => Sum.elim (fun b => if a = b then 1 else 0) fun k =>
      variantsInProof_4 e y ξ v a (E k)

omit [Fintype Φ] in
theorem tangentIdentity_3 {v : Fin s → ι → ℚ} (hvImpl : ∀ a b, v a (e b) = if a = b then 1 else 0)
    (a : Fin s) :
    tangentImpl e y ξ E v a ∘ coordImpl e y ξ E = v a := by
  funext l
  by_cases h : l ∈ Set.range e
  · obtain ⟨b, rfl⟩ := h
    simp [tangentImpl, coordEqInl_2, hvImpl]
  · have h' : coordImpl e y ξ E l = .inr (E.symm (.inl ⟨l, h⟩)) := coordEqInr e y ξ E ⟨l, h⟩
    simp [tangentImpl, h', variantsInProof_4]

omit [Fintype Φ] in
theorem eqnConditionGtValuationIdentity (hy : ∀ a, y (e a) ≠ 0) {v : Fin s → ι → ℚ}
    (hvImpl : ∀ a b, v a (e b) = if a = b then 1 else 0)
    (shiftInProof_7 : ∀ a (l : subalgebraMvPolynomial e), filterInProof_3 y (v a) (ρ l) = 0) :
    NumberFieldAbc.FinalStage.EqnCondition
        (fun k => kerEqIdeal e y ξ E ρ (E k)) (valuationIdentity_4 e y ξ E) (tangentImpl e y ξ E v) := by
  refine ⟨fun a b => by simp [tangentImpl], fun a k => ?_⟩
  have key : ∀ q, ∑ m, tangentImpl e y ξ E v a m * aeval (valuationIdentity_4 e y ξ E)
      (pderiv m (kerEqIdeal e y ξ E ρ q)) = 0 := by
    rintro (l | t | i)
    · rw [aevalEqFilter e y ξ E ρ hy, tangentIdentity_3 e y ξ E hvImpl]
      exact shiftInProof_7 a l
    · rw [aevalEqInr_5]
      simp [tangentImpl, variantsInProof_4]
    · rw [aevalEqInr_2 e y ξ E ρ hy, tangentIdentity_3 e y ξ E hvImpl]
      simp [tangentImpl, variantsInProof_4]
  simpa [mul_comm] using key (E k)

omit [Fintype ι] [Fintype Φ] in
theorem coordShift {N : ℕ} (hN : 2 ≤ N) (l : ι) : SharpInequalityReduction.MatrixDerivationCondition N 1 (subst e y ξ E l) := by
  obtain ⟨h1, h2⟩ := mvPolynomialLeSupportCoeff_12 (coordImpl e y ξ E l) (-shift y l)
  refine ⟨h1, h2.trans ?_⟩
  have := shiftLeAdd_2 y l
  rw [Int.natAbs_neg, pow_one]
  omega

omit [Fintype ι] [Fintype Φ] in
theorem coordShiftInr {N b c : ℕ} (hN : 2 ≤ N) (hρ : ∀ i, SharpInequalityReduction.MatrixDerivationCondition N b (ρ i))
    (hξ : ∀ i, Bounded c (ξ i))
    (q : VariantsImpl e y ξ) : SharpInequalityReduction.MatrixDerivationCondition N (2 * (b + c) + 2) (kerEqIdeal e y ξ E ρ q) := by
  rcases q with l | t | i
  · have h := (SharpInequalityReduction.powLePowRightTotalDegreeNeg ι N b 1 (ρ l) (ρ l) hN).2.2.2.2.2 _ (subst e y ξ E) (hρ l)
        (coordShift e y ξ E hN)
    exact (SharpInequalityReduction.powLePowRightTotalDegreeNeg _ N _ (2 * (b + c) + 2) _ 0 hN).1 h (by omega)
  · simp only [kerEqIdeal]
    obtain ⟨h1, h2⟩ := mvPolynomialLeSupportCoeff_12 (Sum.inr (E.symm (.inr (.inl t))) : Fin s ⊕ Fin r) (-2)
    refine ⟨h1.trans (by omega), h2.trans ?_⟩
    calc 1 + (-2 : ℤ).natAbs ≤ 2 ^ 2 := by norm_num
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
      _ ≤ N ^ (2 * (b + c) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  · have hs := (SharpInequalityReduction.powLePowRightTotalDegreeNeg ι N c 1 (ξ i) (ξ i) hN).2.2.2.2.2 _ (subst e y ξ E)
        (totalDegreeEqDerivation hN (hξ i))
      (coordShift e y ξ E hN)
    have hn := (SharpInequalityReduction.powLePowRightTotalDegreeNeg _ N 0 (c + c * 1) (aeval (subst e y ξ E) (ξ i)) 0 hN).2.1 hs
    have hsum := (SharpInequalityReduction.powLePowRightTotalDegreeNeg _ N 1 (c + c * 1) (X (.inr (E.symm (.inr (.inr i)))))
      (-aeval (subst e y ξ E) (ξ i)) hN).2.2.1 (mvPolynomialInProof_78 hN _) hn
    simp only [kerEqIdeal]
    rw [sub_eq_add_neg]
    exact (SharpInequalityReduction.powLePowRightTotalDegreeNeg _ N _ (2 * (b + c) + 2) _ 0 hN).1 hsum (by omega)

omit [Fintype Φ] in
theorem aevalEqZero_141 (hy : ∀ a, y (e a) ≠ 0) (hT : AevalPderivCondition (Finset.univ.map e) ρ y)
    (q : VariantsImpl e y ξ) :
    aeval (valuationIdentity_4 e y ξ E) (kerEqIdeal e y ξ E ρ q) = 0 := by
  rcases q with l | t | i
  · simp only [kerEqIdeal]
    rw [aevalIdentity_411 e y ξ E hy]
    refine hT.1 l fun hl => l.2 ?_
    obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hl
    exact ⟨a, ha⟩
  · norm_num [kerEqIdeal, valuationIdentity_4, valueImpl]
  · simp only [kerEqIdeal]
    rw [map_sub, aevalIdentity_411 e y ξ E hy]
    simp [valuationIdentity_4, valueImpl]

omit [Fintype ι] [Fintype Φ] in
theorem valuationIdentityNeZero (hy : ∀ a, y (e a) ≠ 0) (k : Fin s ⊕ Fin r) : valuationIdentity_4 e y ξ E k ≠ 0 := by
  rcases k with a | k
  · exact hy a
  · obtain ⟨q, rfl⟩ := E.symm.surjective k
    rcases q with l | t | i
    · simpa [valuationIdentity_4, valueImpl] using shiftNeZero_2 y l
    · norm_num [valuationIdentity_4, valueImpl]
    · simpa [valuationIdentity_4, valueImpl] using i.2

omit [Fintype ι] [Fintype Φ] in
theorem boundedDegreeEqAeval {c : ℕ} (hξ : ∀ i, Bounded c (ξ i)) (k : Fin s ⊕ Fin r) :
    ∃ P : MvPolynomial ι ℤ, Bounded (c + 2) P ∧ valuationIdentity_4 e y ξ E k = aeval y P := by
  rcases k with a | k
  · exact ⟨X (e a), (SharpInequalityReduction.powLePowRightTotalDegreeNeg ι 2 1 (c + 2) (X (e a)) 0 le_rfl).1 (mvPolynomialInProof_78 le_rfl _)
        (by omega),
      by simp [valuationIdentity_4]⟩
  · obtain ⟨q, rfl⟩ := E.symm.surjective k
    rcases q with l | t | i
    · refine ⟨X (l : ι) + C (shift y l), ?_, ?_⟩
      swap
      · simp only [map_add, aeval_X, aeval_C]
        simp [valuationIdentity_4, valueImpl]
      obtain ⟨h1, h2⟩ := mvPolynomialLeSupportCoeff_12 (l : ι) (shift y l)
      have := shiftLeAdd_2 y l
      refine ⟨h1.trans (by omega), h2.trans ?_⟩
      calc 1 + (shift y l).natAbs ≤ 2 ^ 1 := by omega
        _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · refine ⟨C 2, ⟨by rw [totalDegree_C]; omega, ?_⟩, by simp [valuationIdentity_4, valueImpl]⟩
      show supportCoeff (C 2 : MvPolynomial ι ℤ) ≤ 2 ^ (c + 2)
      rw [C_apply, supportCoeffLeNatAbs]
      calc (2 : ℤ).natAbs = 2 ^ 1 := rfl
        _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · exact ⟨ξ i, (SharpInequalityReduction.powLePowRightTotalDegreeNeg ι 2 c (c + 2) (ξ i) 0 le_rfl).1 (hξ i)
          (by omega), by simp [valuationIdentity_4, valueImpl]⟩

end System

end ExplicitBounds.CountingFieldsBounds.TowerConstants.MvPolynomialUnivCondition_4

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory CountingFieldsBounds.TowerConstants.MvPolynomialUnivCondition_4

theorem filterDistinctEquivFin : MvPolynomialUnivCondition_4 := by
  intro N b c s ι Φ _ _ e ρ y ξ hN hρ hT hξ hy
  obtain ⟨v, hMatrixMembership, shiftInProof_7⟩ := filterDistinct e y hT
  let E := (Fintype.equivFin (VariantsImpl e y ξ)).symm
  refine ⟨v, Fintype.card (VariantsImpl e y ξ), fun k => kerEqIdeal e y ξ E ρ (E k), valuationIdentity_4 e y ξ E,
    tangentImpl e y ξ E v, fun i => .inr (E.symm (.inr (.inr i))), linearIndependentInProof_2 e hMatrixMembership,
    Fintype.card_pos_iff.mpr ⟨.inr (.inl ())⟩, ?_,
    fun k => ⟨coordShiftInr e y ξ E ρ hN hρ hξ (E k), aevalEqZero_141 e y ξ E ρ hy hT (E k)⟩,
    matrixNeZero_8 e y ξ E ρ hy hT, valuationIdentityNeZero e y ξ E hy, eqnConditionGtValuationIdentity e y ξ E ρ hy hMatrixMembership shiftInProof_7,
    fun a => rfl, fun i => ⟨by simp [valuationIdentity_4, valueImpl], fun a => by simp [tangentImpl, variantsInProof_4]⟩,
    boundedDegreeEqAeval e y ξ E hξ⟩
  have h1 := cardEqIdeal e
  have h2 : Fintype.card (IntermediateFieldSubmoduleRangeData y ξ) ≤ Fintype.card Φ := Fintype.card_subtype_le _
  simp only [VariantsImpl, Fintype.card_sum, Fintype.card_unit]
  omega

end ExplicitBounds.CountingFieldsBounds.TowerConstants

end
