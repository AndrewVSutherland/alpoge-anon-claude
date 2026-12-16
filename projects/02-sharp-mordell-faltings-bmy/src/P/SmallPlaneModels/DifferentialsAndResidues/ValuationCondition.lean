module
public import P.SmallPlaneModels.DifferentialsAndResidues.SubalgebraRedCondition
public import P.SmallPlaneModels.ChartEquations.Isomorphic2

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial TruncatedWittVectorCarrier
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (TruncatedWittVectorCarrier p k) A] [CharP K p]

structure MonicMonicAevalEqZeroAevalAevalData (M : RedCoordAlgebraMapRedData p k K A) (E : α → A) where
  x : A
  y : A
  s : A
  G : (TruncatedWittVectorCarrier p k)[X][Y]
  Q : α → (TruncatedWittVectorCarrier p k)[X][Y]
  N : ℕ
  monic : G.Monic
  aeval_eq_zero : aevalAeval x y G = 0
  inlDualMem : s ∈ Submodule.span (TruncatedWittVectorCarrier p k) (Set.range E)
  hMulMemSubmodule : x * s ∈ Submodule.span (TruncatedWittVectorCarrier p k) (Set.range E)
  hRedNeZero_3 : M.red s ≠ 0
  aevalAevalIdentity_7 : ∀ a, E a * aevalAeval x y (derivative G) ^ N = aevalAeval x y (Q a) * s
  intermediateFieldEqTop : IntermediateField.adjoin k {M.red x, M.red y} = ⊤
  mvPolynomialInProof_17 : CoeffSubfieldCondition k (M.red x)

namespace MonicMonicAevalEqZeroAevalAevalData
variable {M : RedCoordAlgebraMapRedData p k K A} {E : α → A} (c : MonicMonicAevalEqZeroAevalAevalData M E) {P : valuationSubringInProof k K}

def ValuationCondition (P : valuationSubringInProof k K) : Prop := MvPolynomialSubtypeCondition (M.red c.x) (M.red c.y) (natDegreeMapLeArithmetic c.G) P

omit [CharP K p] in
theorem aevalAevalEqZero : aevalAeval (M.red c.x) (M.red c.y) (natDegreeMapLeArithmetic c.G) = 0 := by
  rw [← M.redEqAevalAeval, c.aeval_eq_zero, map_zero]

omit [CharP K p] in
private theorem aevalAevalMemS {S : Subring A} (hl : ∀ l, algebraMap (TruncatedWittVectorCarrier p k) A l ∈ S) {x y : A}
    (hx : x ∈ S) (hy : y ∈ S) (Q : (TruncatedWittVectorCarrier p k)[X][Y]) : aevalAeval x y Q ∈ S := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine S.mul_mem ?_ (S.pow_mem hy _)
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
    | monomial m l =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
      exact S.mul_mem (hl l) (S.pow_mem hx _)

variable {c}

omit [CharP K p] in
theorem ValuationCondition.redLeOne (h : c.ValuationCondition P) : P.1 (M.red c.y) ≤ 1 :=
  oneBound_18 P (monicInProof_7 c.monic) c.aevalAevalEqZero h.1

omit [CharP K p] in
theorem ValuationCondition.monomialConditionEqRed (h : c.ValuationCondition P) :
    ∃ b, M.MonomialCondition E P b ∧ P.1 (M.red (E b)) = P.1 (M.red c.s) := by
  have hle : ∀ a, P.1 (M.red (E a)) ≤ P.1 (M.red c.s) := by
    intro a
    have e := congrArg (fun u => P.1 (M.red u)) (c.aevalAevalIdentity_7 a)
    simp only [map_mul, map_pow, M.redEqAevalAeval, derivativeIdentity_6] at e
    rw [h.2, one_pow, mul_one] at e
    rw [e]
    exact mul_le_of_le_one_left' (aevalAevalLeOne P h.1 h.redLeOne _)
  have hs0 : P.1 (M.red c.s) ≠ 0 := (Valuation.ne_zero_iff _).2 c.hRedNeZero_3
  have hex : ∃ b, P.1 (M.red c.s) ≤ P.1 (M.red (E b)) := by
    by_contra hallImpl
    simp only [not_exists, not_le] at hallImpl
    have key : ∀ u ∈ Submodule.span (TruncatedWittVectorCarrier p k) (Set.range E), P.1 (M.red u) < P.1 (M.red c.s) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu => obtain ⟨a, rfl⟩ := hu; exact hallImpl a
      | zero => rw [map_zero, map_zero]; exact zero_lt_iff.2 hs0
      | add u w _ _ hu hw => rw [map_add]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu hw)
      | smul l u _ hu =>
        rw [Algebra.smul_def, map_mul, map_mul, M.polynomialIdentityEqAlgebraMap_2]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (algebraMapLeOne P _)) hu
    exact lt_irrefl _ (key _ c.inlDualMem)
  obtain ⟨b, hb⟩ := hex
  have heq := le_antisymm (hle b) hb
  refine ⟨b, ⟨fun h0 => hs0 ?_, fun a => (hle a).trans heq.ge⟩, heq⟩
  rw [← heq, h0, map_zero]

theorem ValuationCondition.oneBound_337 (h : c.ValuationCondition P) {φ : M.Lift} (hφ : P.1 (φ.logHeightLeFinrank_3 c.x) ≤ 1) : P.1 (φ.logHeightLeFinrank_3 c.y) ≤ 1 := by
  have hx : φ.hom c.x ∈ subringInProof_169 p P.1.integer :=
    subringIffCoeff_2.2 ⟨by rw [φ.hRedIdentity_2]; exact h.1, hφ⟩
  have hF : ∀ i j, ((mapRingHomTag (algebraMap k K) c.G).coeff i).coeff j ∈ subringInProof_169 p P.1.integer := by
    intro i j
    simp only [mapRingHomTag, coeff_map, coe_mapRingHom]
    exact tagMemSubring (fun a => algebraMapLeOne P a) _
  have hQ : ∀ i, ((mapRingHomTag (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x))).coeff i ∈
      subringInProof_169 p P.1.integer := by
    intro i
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hF i j) (Subring.pow_mem _ hx _)
  have logHeightLeFinrank : ∀ H : (TruncatedWittVectorCarrier p k)[X][Y], ((mapRingHomTag (algebraMap k K) H).map (evalRingHom (φ.hom c.x))).eval
      (φ.hom c.y) = φ.hom (aevalAeval c.x c.y H) := fun H => by
    rw [map_evalRingHom_eval, φ.aevalAevalEqAlgebraMap_5]
  have h0 : ((mapRingHomTag (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x))).eval (φ.hom c.y) = 0 := by
    rw [logHeightLeFinrank, c.aeval_eq_zero, map_zero]
  have hy0 : toFunCoeff (φ.hom c.y) ∈ P.1.integer := by
    rw [φ.hRedIdentity_2]; exact h.redLeOne
  have hd : toFunCoeff ((derivative ((mapRingHomTag (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x)))).eval
      (φ.hom c.y)) = aevalAeval (M.red c.x) (M.red c.y) (derivative (natDegreeMapLeArithmetic c.G)) := by
    rw [derivative_map, ← derivativeIdentity_22, logHeightLeFinrank, φ.hRedIdentity_2, M.redEqAevalAeval, derivativeIdentity_6]
  have h2 : P.1 (aevalAeval (M.red c.x) (M.red c.y) (derivative (natDegreeMapLeArithmetic c.G))) = 1 := h.2
  have hNeInProof : aevalAeval (M.red c.x) (M.red c.y) (derivative (natDegreeMapLeArithmetic c.G)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at h2; exact zero_ne_one h2
  have hc : (aevalAeval (M.red c.x) (M.red c.y) (derivative (natDegreeMapLeArithmetic c.G)))⁻¹ ∈ P.1.integer := by
    change P.1 _ ≤ 1
    rw [map_inv₀, h2, inv_one]
  have hmem := yMemSubring_2 hQ h0 hy0 hc (by rw [hd]; exact inv_mul_cancel₀ hNeInProof)
  exact (subringIffCoeff_2.1 hmem).2

omit [CharP K p] in
private theorem ValuationCondition.spanIffMvPolynomial (h : c.ValuationCondition P) {φ : M.Lift} (hφ : P.1 (φ.logHeightLeFinrank_3 c.x) ≤ 1)
    (hy : P.1 (φ.logHeightLeFinrank_3 c.y) ≤ 1) (Q : (TruncatedWittVectorCarrier p k)[X][Y]) :
    φ.hom (aevalAeval c.x c.y Q) ∈ subringInProof_169 p P.1.integer :=
  aevalAevalMemS (S := (subringInProof_169 p P.1.integer).comap φ.hom)
    (fun l => by
      rw [Subring.mem_comap, φ.hAlgebraMapEqTag]
      exact tagMemSubring (fun a => algebraMapLeOne P a) l)
    (subringIffCoeff_2.2 ⟨by rw [φ.hRedIdentity_2]; exact h.1, hφ⟩)
    (subringIffCoeff_2.2 ⟨by rw [φ.hRedIdentity_2]; exact h.redLeOne, hy⟩) Q

theorem ValuationCondition.countSizeCoeff (h : c.ValuationCondition P) {φ : M.Lift} (hφ : P.1 (φ.logHeightLeFinrank_3 c.x) ≤ 1) : M.RelIndexCondition E P φ := by
  have hm := h.spanIffMvPolynomial hφ (h.oneBound_337 hφ)
  have hsuImpl : IsUnit c.s := M.redIsUnit _ c.hRedNeZero_3
  have hg1 : P.1 (M.red (aevalAeval c.x c.y (derivative c.G))) = 1 := by
    rw [M.redEqAevalAeval, derivativeIdentity_6]; exact h.2
  have hg0 : M.red (aevalAeval c.x c.y (derivative c.G)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hg1; exact zero_ne_one hg1
  have hgu := M.redIsUnit _ hg0
  have hgi : φ.hom (Ring.inverse (aevalAeval c.x c.y (derivative c.G))) ∈ subringInProof_169 p P.1.integer := by
    refine vMemSubring (hm (derivative c.G)) ?_ ?_
    · rw [← map_mul, Ring.mul_inverse_cancel _ hgu, map_one]
    · rw [φ.hRedIdentity_2, M.redIdentity_8]
      change P.1 _ ≤ 1
      rw [map_inv₀, hg1, inv_one]
  have hr : ∀ a, φ.hom (E a * Ring.inverse c.s) ∈ subringInProof_169 p P.1.integer := by
    intro a
    have e2 : aevalAeval c.x c.y (derivative c.G) ^ c.N * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N
        = 1 := by
      rw [← mul_pow, Ring.mul_inverse_cancel _ hgu, one_pow]
    have e3Impl := Ring.mul_inverse_cancel _ hsuImpl
    have e : E a * Ring.inverse c.s =
        aevalAeval c.x c.y (c.Q a) * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N := by
      linear_combination (Ring.inverse c.s * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N) *
        c.aevalAevalIdentity_7 a - (E a * Ring.inverse c.s) * e2 +
        (aevalAeval c.x c.y (c.Q a) * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N) * e3Impl
    rw [e, map_mul, map_pow]
    exact Subring.mul_mem _ (hm _) (Subring.pow_mem _ hgi _)
  obtain ⟨b, hb, hbs⟩ := h.monomialConditionEqRed
  have hs0 : P.1 (M.red c.s) ≠ 0 := (Valuation.ne_zero_iff _).2 c.hRedNeZero_3
  have hw1 : P.1 (M.red (E b * Ring.inverse c.s)) = 1 := by
    rw [map_mul, M.redIdentity_8, map_mul, map_inv₀, hbs, mul_inv_cancel₀ hs0]
  have hw0 : M.red (E b * Ring.inverse c.s) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hw1; exact zero_ne_one hw1
  have hwu := M.redIsUnit _ hw0
  have hwi : φ.hom (Ring.inverse (E b * Ring.inverse c.s)) ∈ subringInProof_169 p P.1.integer := by
    refine vMemSubring (hr b) ?_ ?_
    · rw [← map_mul, Ring.mul_inverse_cancel _ hwu, map_one]
    · rw [φ.hRedIdentity_2, M.redIdentity_8]
      change P.1 _ ≤ 1
      rw [map_inv₀, hw1, inv_one]
  have hbu := M.redIsUnit _ hb.1
  refine RedCoordAlgebraMapRedData.hbHunit hb fun a => ?_
  have vAddRingChar := Ring.mul_inverse_cancel _ hwu
  have evalIdentity := Ring.mul_inverse_cancel _ hbu
  have e : E a * Ring.inverse (E b) = E a * Ring.inverse c.s * Ring.inverse (E b * Ring.inverse c.s) := by
    linear_combination (-(E a * Ring.inverse (E b))) * vAddRingChar +
      (E a * Ring.inverse c.s * Ring.inverse (E b * Ring.inverse c.s)) * evalIdentity
  rw [e]
  have hmem := Subring.mul_mem _ (hr a) hwi
  rw [← map_mul] at hmem
  exact (subringIffCoeff_2.1 hmem).2

theorem ValuationCondition.singleMemAntidiagonalTupleMem (h : c.ValuationCondition P) : c.x ∈ M.subalgebraInProof_27 E P := by
  obtain ⟨b, hb, hbs⟩ := h.monomialConditionEqRed
  have hvImpl : P.1 (M.red (c.s * Ring.inverse (E b))) = 1 := by
    rw [map_mul, M.redIdentity_8, map_mul, map_inv₀, hbs,
      mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 c.hRedNeZero_3)]
  exact RedCoordAlgebraMapRedData.uMemSubalgebra (RedCoordAlgebraMapRedData.inverseMemSubalgebra hb c.inlDualMem) hvImpl
    (RedCoordAlgebraMapRedData.inverseMemSubalgebra hb c.hMulMemSubmodule) (mul_assoc _ _ _).symm

theorem ValuationCondition.yMembership_6 (h : c.ValuationCondition P) : c.y ∈ M.subalgebraInProof_27 E P :=
  RedCoordAlgebraMapRedData.redBound_3.2 fun φ hφ =>
    ⟨h.redLeOne, h.oneBound_337 (RedCoordAlgebraMapRedData.redBound_3.1 h.singleMemAntidiagonalTupleMem φ hφ).2⟩

theorem ValuationCondition.aevalAevalMemSubalgebra (h : c.ValuationCondition P) (Q : (TruncatedWittVectorCarrier p k)[X][Y]) :
    aevalAeval c.x c.y Q ∈ M.subalgebraInProof_27 E P :=
  aevalAevalMemS (S := (M.subalgebraInProof_27 E P).toSubring) (fun l => (M.subalgebraInProof_27 E P).algebraMap_mem l)
    h.singleMemAntidiagonalTupleMem h.yMembership_6 Q

end MonicMonicAevalEqZeroAevalAevalData
end Arithmetic.CurveReduction
