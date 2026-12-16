module
public import P.SmallPlaneModels.ChartEquations.Arithmetic

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {R S : Type} [CommRing R] [CommRing S] {d d' : ℕ} {q q' : R[X][Y]}

theorem coeffConditionIffCoeff : CoeffCondition_5 d q ↔ ∀ j, q.coeff j = 0 ∨ (q.coeff j).natDegree + j ≤ d := by
  refine ⟨fun h j => or_iff_not_imp_left.2 fun hq => h _ _ (leadingCoeff_ne_zero.2 hq),
    fun h i j hij => ?_⟩
  rcases h j with h0 | h1
  · simp [h0] at hij
  · exact (Nat.add_le_add_right (le_natDegree_of_ne_zero hij) j).trans h1

theorem CoeffCondition_5.mono (h : CoeffCondition_5 d q) (hd : d ≤ d') : CoeffCondition_5 d' q := by
  exact fun i j hij => (h i j hij).trans hd

theorem CoeffCondition_5.minpolyBound (h : CoeffCondition_5 d q) : q.natDegree ≤ d := by
  rcases coeffConditionIffCoeff.1 h q.natDegree with h0 | h1
  · simp [leadingCoeff_eq_zero.1 h0]
  · omega

theorem CoeffCondition_5.coeffLeSub (h : CoeffCondition_5 d q) (j : ℕ) : (q.coeff j).natDegree ≤ d - j := by
  rcases coeffConditionIffCoeff.1 h j with h0 | h1
  · simp [h0]
  · omega

private theorem CoeffCondition_5.coeffEqZero_64 (h : CoeffCondition_5 d q) {i j : ℕ} (hij : ¬i + j ≤ d) :
    (q.coeff j).coeff i = 0 :=
  not_imp_comm.1 (h i j) hij

theorem CoeffCondition_5.add (h : CoeffCondition_5 d q) (h' : CoeffCondition_5 d q') : CoeffCondition_5 d (q + q') := by
  intro i j hij
  by_contra hlt
  rw [coeff_add, coeff_add, h.coeffEqZero_64 hlt, h'.coeffEqZero_64 hlt, add_zero] at hij
  exact hij rfl

theorem CoeffCondition_5.intermediateFieldGt (h : CoeffCondition_5 d q) (h' : CoeffCondition_5 d q') : CoeffCondition_5 d (q - q') := by
  intro i j hij
  by_contra hlt
  rw [coeff_sub, coeff_sub, h.coeffEqZero_64 hlt, h'.coeffEqZero_64 hlt, sub_zero] at hij
  exact hij rfl

theorem CoeffCondition_5.mul (h : CoeffCondition_5 d q) (h' : CoeffCondition_5 d' q') : CoeffCondition_5 (d + d') (q * q') := by
  intro i j hij
  rw [coeff_mul, finsetSum_coeff] at hij
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul] at hx0
  obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx0
  have h1 := h _ _ (left_ne_zero_of_mul hy0)
  have h2 := h' _ _ (right_ne_zero_of_mul hy0)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
  omega

theorem CoeffCondition_5.pow (h : CoeffCondition_5 d q) (m : ℕ) : CoeffCondition_5 (m * d) (q ^ m) := by
  induction m with
  | zero =>
    intro i j hij
    rw [pow_zero, coeff_one] at hij
    split_ifs at hij with hj
    · rw [coeff_one] at hij
      split_ifs at hij with hi
      · omega
      · exact absurd rfl hij
    · exact absurd (coeff_zero i) hij
  | succ m ih => rw [pow_succ, add_one_mul]; exact ih.mul h

theorem CoeffCondition_5.mprInProof {ι : Type} (s : Finset ι) {f : ι → R[X][Y]} (h : ∀ i ∈ s, CoeffCondition_5 d (f i)) :
    CoeffCondition_5 d (∑ i ∈ s, f i) := by
  exact Finset.sum_induction _ (CoeffCondition_5 d) (fun _ _ => CoeffCondition_5.add) (fun i j hij => by simp at hij) h

theorem coeffCondition_9 {p : R[X]} (hp : p.natDegree ≤ d) : CoeffCondition_5 d (C p) := by
  intro i j hij
  rw [coeff_C] at hij
  split_ifs at hij with hj
  · have := le_natDegree_of_ne_zero hij
    omega
  · simp at hij

theorem coeffCondition_10 : CoeffCondition_5 1 (Y : R[X][Y]) := by
  intro i j hij
  rw [coeff_X] at hij
  split_ifs at hij with hj
  · rw [coeff_one] at hij
    split_ifs at hij with hi
    · omega
    · exact absurd rfl hij
  · exact absurd (coeff_zero i) hij

theorem CoeffCondition_5.derivPowerSeries (h : CoeffCondition_5 d q) : CoeffCondition_5 (d - 1) (derivative q) := by
  intro i j hij
  rw [coeff_derivative, ← Nat.cast_succ, coeff_mul_natCast] at hij
  have := h i (j + 1) (left_ne_zero_of_mul hij)
  omega

theorem CoeffCondition_5.map (h : CoeffCondition_5 d q) (f : R →+* S) : CoeffCondition_5 d (q.map (mapRingHom f)) := by
  intro i j hij
  rw [coeff_map, coe_mapRingHom, coeff_map] at hij
  exact h i j fun h0 => hij (by rw [h0, map_zero])

theorem CoeffCondition_5.keyMvPolynomial {f : R →+* S} (hf : Function.Injective f)
    (h : CoeffCondition_5 d (q.map (mapRingHom f))) : CoeffCondition_5 d q := by
  intro i j hij
  refine h i j ?_
  rw [coeff_map, coe_mapRingHom, coeff_map]
  exact fun h0 => hij (hf (by rw [h0, map_zero]))

private theorem CoeffCondition_5.aevalAevalEqRange [Algebra R S] (h : CoeffCondition_5 d q) (u v : S) :
    aevalAeval u v q = ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
      algebraMap R S ((q.coeff j).coeff i) * u ^ i * v ^ j := by
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h.minpolyBound)]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := h.coeffLeSub j
  rw [Finset.mem_range] at hj
  rw [aeval_eq_sum_range' (n := d + 1 - j) (by omega), Finset.sum_mul]
  simp only [Algebra.smul_def]

theorem CoeffCondition_5.aevalAevalEqAeval [Algebra R S] (h : CoeffCondition_5 d q) (u v : S) :
    aevalAeval u v q = rangeNatDegree_3 d q 1 u v := by
  rw [h.aevalAevalEqRange, rangeNatDegree_3]
  simp only [one_pow, mul_one]

theorem mulEqPow_23 [Algebra R S] (d : ℕ) (q : R[X][Y]) (t w u v : S) :
    rangeNatDegree_3 d q (t * w) (t * u) (t * v) = t ^ d * rangeNatDegree_3 d q w u v := by
  simp only [rangeNatDegree_3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  obtain ⟨k, rfl⟩ : ∃ k, d = i + j + k := ⟨d - i - j, by omega⟩
  rw [show i + j + k - i - j = k by omega]
  ring

theorem CoeffCondition_5.aevalIdentity_66 {E : Type} [Field E] [Algebra R E] (h : CoeffCondition_5 d q) {w : E}
    (hw : w ≠ 0) (u v : E) : rangeNatDegree_3 d q w u v = w ^ d * aevalAeval (u / w) (v / w) q := by
  rw [h.aevalAevalEqAeval, ← mulEqPow_23, mul_one, mul_div_cancel₀ _ hw, mul_div_cancel₀ _ hw]

section SubgroupCoreConditionCondition

variable [Algebra R S] {io : Type} {e : io → S} {m m' : ℕ}

theorem mvPolynomialIff_23 {s : S} :
    s ∈ submoduleSubalgebraOpens R e m ↔ ∃ Φ : MvPolynomial io R, Φ.IsHomogeneous m ∧ MvPolynomial.aeval e Φ = s := by
  simp [submoduleSubalgebraOpens, Submodule.mem_map]

theorem submoduleIdentity_149 : submoduleSubalgebraOpens R e 1 = Submodule.span R (Set.range e) := by
  rw [submoduleSubalgebraOpens, MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
    ← Set.range_comp]
  simp [Function.comp_def]

theorem mulMemAdd_31 {s t : S} (hs : s ∈ submoduleSubalgebraOpens R e m) (ht : t ∈ submoduleSubalgebraOpens R e m') :
    s * t ∈ submoduleSubalgebraOpens R e (m + m') := by
  obtain ⟨Φ, hΦ, rfl⟩ := mvPolynomialIff_23.1 hs
  obtain ⟨Ψ, hΨ, rfl⟩ := mvPolynomialIff_23.1 ht
  exact mvPolynomialIff_23.2 ⟨Φ * Ψ, hΦ.mul hΨ, map_mul _ _ _⟩

theorem powMemMul_14 {s : S} (hs : s ∈ submoduleSubalgebraOpens R e m) (j : ℕ) :
    s ^ j ∈ submoduleSubalgebraOpens R e (j * m) := by
  obtain ⟨Φ, hΦ, rfl⟩ := mvPolynomialIff_23.1 hs
  exact mvPolynomialIff_23.2 ⟨Φ ^ j, by rw [mul_comm]; exact hΦ.pow j, map_pow _ _ _⟩

theorem submoduleSumMemMem {w u v : S} (hw : w ∈ submoduleSubalgebraOpens R e 1) (hu : u ∈ submoduleSubalgebraOpens R e 1)
    (hvImpl : v ∈ submoduleSubalgebraOpens R e 1) (d : ℕ) (q : R[X][Y]) : rangeNatDegree_3 d q w u v ∈ submoduleSubalgebraOpens R e d := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rw [mul_assoc, mul_assoc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  convert mulMemAdd_31 (powMemMul_14 hu i)
    (mulMemAdd_31 (powMemMul_14 hvImpl j) (powMemMul_14 hw (d - i - j))) using 2
  omega

end SubgroupCoreConditionCondition

end Arithmetic.CurveReduction
