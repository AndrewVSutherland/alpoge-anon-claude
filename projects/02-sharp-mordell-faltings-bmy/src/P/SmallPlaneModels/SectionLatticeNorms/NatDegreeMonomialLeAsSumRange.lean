module
public import P.SmallPlaneModels.WittVectorCoeffs.LogBound

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField AbcStatement

variable {Ω : Type*} (F : Ω → Type) [∀ o, Field (F o)] [∀ o, NumberField (F o)] (H : Ω → ℝ)

def subringInProof_31 : Subring (∀ o, F o) where
  carrier := {x | ∃ C : ℝ, ∀ o, ht (x o) ≤ C * max 1 (H o)}
  zero_mem' := ⟨0, fun o => by simp⟩
  one_mem' := ⟨0, fun o => by simp⟩
  neg_mem' := fun ⟨C, h⟩ => ⟨C, fun o => by simpa using h o⟩
  mul_mem' := fun {x y} ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', fun o =>
    (mulLeAdd_2 (x o) (y o)).trans (by linarith [h o, h' o])⟩
  add_mem' := fun {x y} ⟨C, h⟩ ⟨C', h'⟩ => ⟨Real.log 2 + C + C', fun o =>
    (addLeLog_2 (x o) (y o)).trans (by
      have := mul_le_mul_of_nonneg_left (le_max_left 1 (H o)) (Real.log_nonneg one_le_two)
      linarith [h o, h' o])⟩

namespace subringInProof_31

variable {F H}

def valueImpl (o : Ω) : subringInProof_31 F H →+* F o := (Pi.evalRingHom F o).comp (subringInProof_31 F H).subtype

@[simp] theorem valueEqAlgebraMap_2 (o : Ω) (x : subringInProof_31 F H) : valueImpl o x = x.1 o := rfl

theorem ringHomIffBind {x : ∀ o, F o} : x ∈ subringInProof_31 F H ↔ ∃ C : ℝ, ∀ o, ht (x o) ≤ C * max 1 (H o) := Iff.rfl

theorem subringIffMul (hH : ∀ o, 1 ≤ H o) {x : ∀ o, F o} :
    x ∈ subringInProof_31 F H ↔ ∃ C : ℝ, ∀ o, ht (x o) ≤ C * H o := by
  rw [ringHomIffBind]
  exact exists_congr fun C => forall_congr' fun o => by rw [max_eq_right (hH o)]

theorem sMemSubmodule {x : ∀ o, F o} (C : ℝ) (hC : 0 ≤ C) (h : ∀ o, ht (x o) ≤ C * (H o + 1)) :
    x ∈ subringInProof_31 F H :=
  ringHomIffBind.mpr ⟨2 * C, fun o => (h o).trans <| by
    nlinarith [le_max_left 1 (H o), le_max_right 1 (H o)]⟩

theorem detDistinct {x : ∀ o, F o} (hx : x ∈ subringInProof_31 F H) : (fun o => (x o)⁻¹) ∈ subringInProof_31 F H := by
  obtain ⟨C, hC⟩ := ringHomIffBind.mp hx
  exact ringHomIffBind.mpr ⟨C, fun o => by simpa using hC o⟩

private theorem mulLeMax_21 {α : Type*} (s : Finset α) (C : α → ℝ) {i : α} (hi : i ∈ s) {m : ℝ}
    (hm : 0 ≤ m) : C i * m ≤ (∑ j ∈ s, max 0 (C j)) * m :=
  mul_le_mul_of_nonneg_right ((le_max_right 0 (C i)).trans
    (Finset.single_le_sum (fun j _ => le_max_left 0 (C j)) hi)) hm

private theorem maxNonneg_11 {α : Type*} (s : Finset α) (C : α → ℝ) : 0 ≤ ∑ j ∈ s, max 0 (C j) :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

private theorem maxNonneg_15 {α : Type*} (s : Finset α) (x : α → ∀ o, F o)
    (hx : ∀ i ∈ s, x i ∈ subringInProof_31 F H) (h0 : ∀ i ∉ s, ∀ o, x i o = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i o, ht (x i o) ≤ C * max 1 (H o) := by
  classical
  choose! C hC using fun i hi => ringHomIffBind.mp (hx i hi)
  refine ⟨∑ j ∈ s, max 0 (C j), maxNonneg_11 s C, fun i o => ?_⟩
  have hM : (0 : ℝ) ≤ max 1 (H o) := zero_le_one.trans (le_max_left _ _)
  by_cases hi : i ∈ s
  · exact (hC i hi o).trans (mulLeMax_21 s C hi hM)
  · rw [h0 i hi o, valueEqZero_19]
    exact mul_nonneg (maxNonneg_11 s C) hM

theorem ptsLeEval {α : Type*} [Finite α] (x : α → subringInProof_31 F H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i o, ht ((x i).1 o) ≤ C * max 1 (H o) := by
  obtain ⟨_⟩ := nonempty_fintype α
  exact maxNonneg_15 Finset.univ (fun i => (x i).1) (fun i _ => (x i).2) (by simp)

theorem algebraMapEqX {α : Type*} [Finite α] (x : α → subringInProof_31 F H) (c : Ω → α) :
    (fun o => (x (c o)).1 o) ∈ subringInProof_31 F H := by
  obtain ⟨C, -, hC⟩ := ptsLeEval x
  exact ringHomIffBind.mpr ⟨C, fun o => hC (c o) o⟩

theorem yMemSubring {α : Type*} [Finite α] (x : α → subringInProof_31 F H) {y : ∀ o, F o}
    (h : ∀ o, y o = 0 ∨ ∃ i, y o = (x i).1 o) : y ∈ subringInProof_31 F H := by
  obtain ⟨C, hC0Impl, hC⟩ := ptsLeEval x
  refine ringHomIffBind.mpr ⟨C, fun o => ?_⟩
  rcases h o with h | ⟨i, h⟩
  · rw [h, valueEqZero_19]
    exact mul_nonneg hC0Impl (zero_le_one.trans (le_max_left _ _))
  · rw [h]
    exact hC i o

theorem castRingHomMembership (N : Ω → ℕ) (C : ℝ) (h : ∀ o, Real.log (N o) ≤ C * max 1 (H o)) :
    (fun o => (N o : F o)) ∈ subringInProof_31 F H :=
  ringHomIffBind.mpr ⟨C, fun o => (logBound_10 (N o)).trans (h o)⟩

theorem homogeneousComponentMemGen {Ω' : Type*} (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o))
    {x : ∀ o, F o} (hx : x ∈ subringInProof_31 F H) :
    (fun o => x (φ o)) ∈ subringInProof_31 (fun o => F (φ o)) H' := by
  obtain ⟨C₀, hC₀⟩ := ringHomIffBind.mp hx
  refine ringHomIffBind.mpr ⟨max C₀ 0 * max 1 C, fun o => ?_⟩
  have hM : 1 ≤ max 1 (H' o) := le_max_left _ _
  have h1 : max 1 (H (φ o)) ≤ max 1 C * max 1 (H' o) :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hM)
      ((hH o).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hM)))
  calc ht (x (φ o)) ≤ C₀ * max 1 (H (φ o)) := hC₀ (φ o)
    _ ≤ max C₀ 0 * max 1 (H (φ o)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (le_max_left _ _))
    _ ≤ max C₀ 0 * (max 1 C * max 1 (H' o)) := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = max C₀ 0 * max 1 C * max 1 (H' o) := (mul_assoc _ _ _).symm

theorem aevalEqPolynomial_3 (P : ∀ o, Polynomial (F o)) (D : ℕ) (hD : ∀ o, (P o).natDegree ≤ D)
    (hP : ∀ i, (fun o => (P o).coeff i) ∈ subringInProof_31 F H) :
    ∃ Q : Polynomial (subringInProof_31 F H), Q.natDegree ≤ D ∧ ∀ o, Q.map (valueImpl o) = P o := by
  refine ⟨∑ i ∈ Finset.range (D + 1), Polynomial.monomial i ⟨_, hP i⟩,
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), fun o => ?_⟩
  conv_rhs => rw [(P o).as_sum_range' (D + 1) (Nat.lt_succ_of_le (hD o))]
  simp [Polynomial.map_sum]

theorem totalDegreeIdentity_15 {σ : Type*} [Finite σ] (P : ∀ o, MvPolynomial σ (F o)) (D : ℕ)
    (hD : ∀ o, (P o).totalDegree ≤ D) (hP : ∀ m, (fun o => (P o).coeff m) ∈ subringInProof_31 F H) :
    ∃ Q : MvPolynomial σ (subringInProof_31 F H), Q.totalDegree ≤ D ∧ ∀ o, Q.map (valueImpl o) = P o := by
  classical
  set S := (Finsupp.finite_of_degree_le (σ := σ) D).toFinset
  refine ⟨∑ m ∈ S, MvPolynomial.monomial m ⟨_, hP m⟩,
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_), fun o => ?_⟩
  · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simpa [S, Finsupp.sum, Finsupp.degree_apply] using hm)
  · ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp fun hs => hm (by
        simpa [S, Finsupp.sum, Finsupp.degree_apply] using (MvPolynomial.le_totalDegree hs).trans (hD o))]
      simp

theorem natDegreeIdentity_11 (P : ∀ o, Polynomial (Polynomial (F o))) (D : ℕ) (hD : ∀ o, (P o).natDegree ≤ D)
    (hD' : ∀ o j, ((P o).coeff j).natDegree ≤ D)
    (hP : ∀ i j, (fun o => ((P o).coeff j).coeff i) ∈ subringInProof_31 F H) :
    ∃ Q : Polynomial (Polynomial (subringInProof_31 F H)), Q.natDegree ≤ D ∧ (∀ j, (Q.coeff j).natDegree ≤ D) ∧
      ∀ o, Q.map (Polynomial.mapRingHom (valueImpl o)) = P o := by
  choose Q hQ hQP using fun j =>
    aevalEqPolynomial_3 (fun o => (P o).coeff j) D (fun o => hD' o j) (fun i => hP i j)
  refine ⟨∑ j ∈ Finset.range (D + 1), Polynomial.monomial j (Q j),
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
    fun j => ?_, fun o => ?_⟩
  · simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs
    exacts [hQ j, by simp]
  · conv_rhs => rw [(P o).as_sum_range' (D + 1) (Nat.lt_succ_of_le (hD o))]
    simp [Polynomial.map_sum, hQP]

theorem valueNonneg_371 (Q : Polynomial (subringInProof_31 F H)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i o, ht ((Q.map (valueImpl o)).coeff i) ≤ C * max 1 (H o) := by
  obtain ⟨C, hC0Impl, hC⟩ := maxNonneg_15 Q.support (fun i => (Q.coeff i).1)
    (fun i _ => (Q.coeff i).2) (fun i hi o => by simp [Polynomial.notMem_support_iff.mp hi])
  exact ⟨C, hC0Impl, fun i o => by simpa using hC i o⟩

theorem valueNonneg_183 {σ : Type*} (Q : MvPolynomial σ (subringInProof_31 F H)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m o, ht ((Q.map (valueImpl o)).coeff m) ≤ C * max 1 (H o) := by
  obtain ⟨C, hC0Impl, hC⟩ := maxNonneg_15 Q.support (fun m => (Q.coeff m).1)
    (fun m _ => (Q.coeff m).2) (fun m hm o => by simp [MvPolynomial.notMem_support_iff.mp hm])
  exact ⟨C, hC0Impl, fun m o => by simpa [MvPolynomial.coeff_map] using hC m o⟩

theorem polynomialNonneg (Q : Polynomial (Polynomial (subringInProof_31 F H))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j o,
      ht (((Q.map (Polynomial.mapRingHom (valueImpl o))).coeff j).coeff i) ≤ C * max 1 (H o) := by
  classical
  choose C hC0Impl hC using fun j => valueNonneg_371 (Q.coeff j)
  refine ⟨∑ j ∈ Q.support, max 0 (C j), maxNonneg_11 _ _, fun i j o => ?_⟩
  have hM : (0 : ℝ) ≤ max 1 (H o) := zero_le_one.trans (le_max_left _ _)
  rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom]
  by_cases hj : j ∈ Q.support
  · exact (hC j i o).trans (mulLeMax_21 _ _ hj hM)
  · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.map_zero, Polynomial.coeff_zero, valueEqZero_19]
    exact mul_nonneg (maxNonneg_11 _ C) hM

end subringInProof_31

end Arithmetic.CurveReduction
