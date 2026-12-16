import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.NumberFieldDescent.LogHeightLogHeightSwap
set_option autoImplicit false

attribute [local irreducible] EffectiveElimination.iteratedTower

namespace SmallPointsDescent.IrreducibleLocalTheory
end SmallPointsDescent.IrreducibleLocalTheory
namespace SmallPointsDescentNumberField.IrreducibleLocalTheory
open SmallPointsDescent SmallPointsDescent.IrreducibleLocalTheory
variable [matrixInProof_40]
open MvPolynomial Height Matrix
open FunctionFieldHeights (AlgebraicClosureCarrier)
noncomputable section

theorem natDegreeNeEval : SmallPointsDescentNumberField.M.CardCondition_2 := by
  intro α ι V _ _ _ v φ u U hU hvImpl hu hφ
  classical
  have hU0Impl : (0 : ℝ) ≤ U := by linarith
  let b := Module.Basis.ofVectorSpace NumberFieldFinrankCarrier AlgebraicClosureCarrier
  let matrixSingle : Module.Basis.ofVectorSpaceIndex NumberFieldFinrankCarrier AlgebraicClosureCarrier → ι → NumberFieldFinrankCarrier := fun j l => b.repr (u l) j
  let s := Finset.univ.biUnion fun l => (b.repr (u l)).support
  have hsub : ∀ l, (b.repr (u l)).support ⊆ s := fun l j hj => Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hj⟩
  have hdec : u = ∑ j ∈ s, b j • (fun l => ((matrixSingle j l : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)) := by
    funext l
    rw [Finset.sum_apply]
    refine (b.linearCombination_repr (u l)).symm.trans ?_
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (hsub l) (fun i a => a • b i) (fun j _ => zero_smul NumberFieldFinrankCarrier (b j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (mulIdentity_190 _ _).trans (mul_comm _ _)
  obtain ⟨j, hj⟩ : ∃ j, φ (fun l => ((matrixSingle j l : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hφ
    rw [hdec, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, h j, smul_zero]
  have hwe : ∀ a, ∑ l, matrixSingle j l * v a l = 0 := fun a => by
    have := congrArg (fun x => b.repr x j) (hu a)
    simp only [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [show u l * ((v a l : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier) = v a l • u l by rw [mulIdentity_190, mul_comm],
      map_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only [matrixSingle]
    ring
  have hws : ∀ l, u l = 0 → matrixSingle j l = 0 := fun l hl => by
    simp only [matrixSingle, hl, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hsplit : ∀ f : ι → NumberFieldFinrankCarrier, (∀ l, u l = 0 → f l = 0) → ∑ l : {l // u l ≠ 0}, f l.1 = ∑ l, f l :=
    fun f hf => by
      have h0 : ∑ l : {x // ¬ u x ≠ 0}, f l.1 = 0 := Finset.sum_eq_zero fun l _ => hf l.1 (not_not.1 l.2)
      have := Fintype.sum_subtype_add_sum_subtype (fun l => u l ≠ 0) f
      rw [h0, add_zero] at this
      exact this
  let N : Submodule NumberFieldFinrankCarrier (ι → AlgebraicClosureCarrier) := (LinearMap.ker φ).restrictScalars NumberFieldFinrankCarrier
  let E : ({l // u l ≠ 0} → NumberFieldFinrankCarrier) →ₗ[NumberFieldFinrankCarrier] (ι → AlgebraicClosureCarrier) :=
    { toFun := fun x l => if h : u l ≠ 0 then ((x ⟨l, h⟩ : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier) else 0
      map_add' := fun x y => by
        funext l
        rcases eq_or_ne (u l) 0 with h | h <;> simp [h]
      map_smul' := fun c x => by
        funext l
        rcases eq_or_ne (u l) 0 with h | h <;> simp [h, mulIdentity_190] }
  let φ' := N.mkQ ∘ₗ E
  have hφ' : ∀ x, φ' x ≠ 0 ↔ φ (E x) ≠ 0 := fun x => by
    simp only [φ', N, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, ne_eq,
      Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem, LinearMap.mem_ker]
  let R : α → {l // u l ≠ 0} → NumberFieldFinrankCarrier := fun a l => v a l.1
  have hR : ∀ a, ProjectiveDynamics.varLocalHeight (R a) ≤ (Fintype.card ι : ℝ) * U := fun a => by
    refine (div_le_div_of_nonneg_right (logHeightBound_13 _) finrankStrictBound.le).trans ?_
    rw [Finset.sum_div]
    calc ∑ l, logHeight₁ (R a l) / Module.finrank ℚ NumberFieldFinrankCarrier ≤ ∑ _l : {l // u l ≠ 0}, U :=
          Finset.sum_le_sum fun l _ => by rw [← logHeightIdentity_6]; exact hvImpl a l.1
      _ = Fintype.card {l // u l ≠ 0} * U := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card ι * U := mul_le_mul_of_nonneg_right (by exact_mod_cast Fintype.card_subtype_le _) hU0Impl
  have hE : E (fun l => matrixSingle j l.1) = fun l => ((matrixSingle j l : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier) := by
    funext l
    change (if h : u l ≠ 0 then ((matrixSingle j l : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier) else 0) = _
    rcases eq_or_ne (u l) 0 with h | h
    · rw [dif_neg (not_not.2 h), hws l h, ZeroMemClass.coe_zero]
    · rw [dif_pos h]
  obtain ⟨y, hy0, hy1, hy2⟩ := ProjectiveDynamics.small R (mul_nonneg (Nat.cast_nonneg _) hU0Impl) hR φ'
    ⟨fun l => matrixSingle j l.1, by rw [hφ', hE]; exact hj, fun a => by
      simp only [dotProduct, R]
      have hs := hsplit (fun l => v a l * matrixSingle j l) (fun l hl => by simp [hws l hl])
      try simp only at hs
      rw [hs, ← hwe a]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _⟩
  have hyneImpl : y ≠ 0 := fun h => hy0 (by rw [h, map_zero])
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hyneImpl
  replace hm : y m ≠ 0 := by simpa using hm
  have hcs : (Fintype.card {l // u l ≠ 0} : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_subtype_le _
  have hT : ((2 * Fintype.card ι * Fintype.card ι : ℕ) : ℝ) ≤ (EffectiveElimination.T 10 (Fintype.card ι) : ℕ) := by
    exact_mod_cast mulBoundInProof_75 _
  push_cast at hT
  have hbdImpl : ProjectiveDynamics.varLocalHeight y ≤ (EffectiveElimination.T 10 (Fintype.card ι) : ℕ) * U := by
    have hn0Impl : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hcs0 : (0 : ℝ) ≤ Fintype.card {l // u l ≠ 0} := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_right hcs (mul_nonneg hn0Impl hU0Impl)
    have e2 : (Fintype.card {l // u l ≠ 0} : ℝ) ^ 2 ≤ Fintype.card ι * Fintype.card ι := by nlinarith
    have e3Impl : (Fintype.card ι : ℝ) * Fintype.card ι ≤ Fintype.card ι * Fintype.card ι * U :=
      le_mul_of_one_le_right (mul_nonneg hn0Impl hn0Impl) hU
    have e4 := mul_le_mul_of_nonneg_right hT hU0Impl
    nlinarith
  refine ⟨fun l => if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0, ?_, fun a => ?_, ?_, fun l hl => ?_⟩
  · intro l
    dsimp only
    rcases eq_or_ne (u l) 0 with h | h
    · rw [dif_neg (not_not.2 h), logHeightIdentity_6, logHeight₁_zero, zero_div]
      exact mul_nonneg (Nat.cast_nonneg _) hU0Impl
    · rw [dif_pos h]
      exact (hdivImpl y _ _).trans hbdImpl
  · have hs := hsplit (fun l => (if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0) * v a l)
      (fun l hl => by simp [hl])
    try simp only at hs
    dsimp only
    rw [← hs]
    have h1 := hy1 a
    simp only [dotProduct, R] at h1
    calc ∑ l : {l // u l ≠ 0}, (if h : u l.1 ≠ 0 then y ⟨l.1, h⟩ / y m else 0) * v a l.1
          = ∑ l : {l // u l ≠ 0}, (v a l.1 * y l) / y m :=
            Finset.sum_congr rfl fun l _ => by rw [dif_pos l.2, Subtype.coe_eta]; ring
      _ = (∑ l : {l // u l ≠ 0}, v a l.1 * y l) / y m := (Finset.sum_div _ _ _).symm
      _ = 0 := by rw [h1, zero_div]
  · have hEImpl : (fun l => (((if h : u l ≠ 0 then y ⟨l, h⟩ / y m else 0 : NumberFieldFinrankCarrier)) : AlgebraicClosureCarrier)) =
        ((y m : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)⁻¹ • E y := by
      funext l
      rcases eq_or_ne (u l) 0 with h | h
      · change _ = ((y m : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)⁻¹ * (if h : u l ≠ 0 then ((y ⟨l, h⟩ : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier) else 0)
        rw [dif_neg (not_not.2 h), dif_neg (not_not.2 h), ZeroMemClass.coe_zero, mul_zero]
      · change _ = ((y m : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)⁻¹ * (if h : u l ≠ 0 then ((y ⟨l, h⟩ : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier) else 0)
        rw [dif_pos h, dif_pos h, mapDivAlgebraMapEq, div_eq_inv_mul]
    rw [hEImpl, map_smul]
    exact smul_ne_zero (inv_ne_zero (valueNeZero_48 hm)) ((hφ' y).1 hy0)
  · simp [hl]

end
end SmallPointsDescentNumberField.IrreducibleLocalTheory

