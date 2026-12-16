import P.ExplicitAbelianVarieties.ThetaFunctions.NormBound
import P.ExplicitAbelianVarieties.ThetaHeightBounds.ExplicitBounds
import P.ExplicitAbelianVarieties.SearchProcedure.FoundationsLemmas

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open MvPolynomial NumberField Height Module Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def intermediateFieldInProof_3 (M : ℕ) (Ω : Matrix ν ν ℂ) (b : FactorialCarrier ν M) : ℂ :=
  expInProof_6 Ω (explicitBounds_4 b)

noncomputable def elimInProof_18 (Ω : Matrix ν ν ℂ) (a : FinInProof ν) (j : Option ν) : ℂ :=
  ∑' l : ν → ℤ, j.elim 1 (fun i => (l i : ℂ) + a.1 i) *
    expInProof_3 ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) + (fun i =>
      2 * (l i : ℂ) + a.1 i) ⬝ᵥ explicitBounds_5 a.2)

noncomputable def fieldIdentity (N : ℕ) (Ω : Matrix ν ν ℂ) (a : FinInProof ν) :
    Matrix (FactorialCarrier ν N) (Option ν) ℂ :=
  of fun b j => expInProof_3 (explicitBounds (explicitBounds_4 b) a) * elimInProof_18 Ω
    (a + explicitBounds_4 b) j

noncomputable def valuationIdentity_4 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : FinInProof ν) (b : FactorialCarrier ν N) : ℂ :=
  fieldIdentity N Ω a b none

noncomputable def tangentImpl (N : ℕ) (Ω : Matrix ν ν ℂ) (a : FinInProof ν) (I : Option ν →
    FactorialCarrier ν N) : ℂ :=
  ((fieldIdentity N Ω a).submatrix I id).det

noncomputable def nNeValuation (M : ℕ) (l : (ν → ℤ) × (ν → ℤ)) : FinInProof ν :=
  (M : ℝ)⁻¹ • explicitBounds_2 l

end

def IdealSpanCondition {L ι : Type} [Field L] (i : L →+* ℂ) (y : ι → L) (v : ι → ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ v = κ • (i ∘ y)

structure MatrixRootIntermediateFieldData (g M : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  i : L →+* ℂ
  y : FactorialCarrier (Fin g) M → L
  pNeEval : IsSymmPosDefCondition Ω
  root : ∃ ζ, i ζ = expInProof_3 (1 / M ^ 2)
  addSubgroupInProof_4 : IdealSpanCondition i y (intermediateFieldInProof_3 M Ω)

def NumberFieldLogHeightCondition_4 (g M : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L),
  logHeight z.y ≤ C (finrank ℚ L) * (1 + Real.log |(discr L : ℝ)|)

def ComputableCondition_2 (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop := ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ NumberFieldLogHeightCondition_4 g (M g) (C g)

def MatrixTangentCondition (g N : ℕ) : Prop :=
  ∀ Ω : Matrix (Fin g) (Fin g) ℂ, IsSymmPosDefCondition Ω → ∀ a, tangentImpl N Ω a ≠ 0

def NumberFieldTangentCondition (g N M c : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L) l w,
  IdealSpanCondition z.i w (tangentImpl N z.Ω (nNeValuation M l)) →
    (g + 2) * logHeight z.y ≤ logHeight w + c * finrank ℚ L

def ComputableCondition_22 : Prop := ∃ (N : ℕ → ℕ) (c : ℕ → ℕ → ℕ), Computable N ∧ Computable₂ c ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ MatrixTangentCondition g (N g) ∧ ∀ M ≠ 0, N g ∣ M → NumberFieldTangentCondition g (N g) M (c g M)

def MvPolynomialMatrixCondition_2 : Prop :=
  ∀ (g N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (Q : MvPolynomial (FactorialCarrier (Fin g) N) ℂ),
  IsSymmPosDefCondition Ω →
  Q.IsHomogeneous k → (∀ a, eval (valuationIdentity_4 N Ω a) Q = 0) →
    ∀ a j, ∑ b, eval (valuationIdentity_4 N Ω a) (pderiv b Q) * fieldIdentity N Ω a b j = 0

def NumberFieldValuationIdentity : Prop :=
  ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L), M ≠ 0 → N ∣ M →
  ∀ l, ∃ x, IdealSpanCondition z.i x (valuationIdentity_4 N z.Ω (nNeValuation M l)) ∧ logHeight x ≤ logHeight z.y

def MatrixMvPolynomialCondition_6 : Prop := ∀ (g N M k r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (S : Finset (MvPolynomial (Fin r × FactorialCarrier (Fin g) N) ℂ)), IsSymmPosDefCondition Ω → Even N → M ≠ 0 →
    N * k.factorial ∣ M →
  ∑ H ∈ S, H.totalDegree ≤ k →
  (∀ H ∈ S, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
    ∃ a : Fin r → FinInProof (Fin g), eval (fun v => valuationIdentity_4 N Ω (a v.1) v.2) H ≠ 0) →
  ∃ l : Fin r → _, ∀ H ∈ S, eval (fun v => valuationIdentity_4 N Ω (nNeValuation M (l v.1)) v.2) H ≠ 0

def EvalMvPolynomialCondition (k : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L),
  Even N → MatrixTangentCondition g N → M ≠ 0 → N * (k g N).factorial ∣ M →
  ∃ (f : Option (Fin g) → FactorialCarrier (Fin g) N) (d : ℕ) (ρ : FactorialCarrier (Fin g) N →
    (Fin d → Option (Option (Fin g))) → L), d ≤ k g N ∧
    (∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (valuationIdentity_4 N z.Ω a ∘ f) Q = 0) → Q = 0) ∧
    logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ k g N * (logHeight z.y + finrank ℚ L) ∧
    ∀ b ∉ Set.range f, let Q : MvPolynomial _ ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b f)
      (∀ a, eval (valuationIdentity_4 N z.Ω a) Q = 0) ∧ ∃ a, eval (valuationIdentity_4 N z.Ω a) (pderiv b Q) ≠ 0

def PrimeCharPCondition : Prop := ∀ (e : ℕ → ℕ) (k : ℕ → ℕ → ℕ), ∃ m r : ℕ → ℕ → ℕ,
  (Computable e → Computable₂ k → Computable₂ m ∧ Computable₂ r) ∧ ∀ C, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C →
    MvPolynomialMatrixCondition_2 →
    NumberFieldValuationIdentity → MatrixMvPolynomialCondition_6 → EvalMvPolynomialCondition k → ∀ g N c, N ≠ 0 → Even N → MatrixTangentCondition g N →
      NumberFieldTangentCondition g N (N * (m g N + 1)) c →
        NumberFieldLogHeightCondition_4 g (N * (m g N + 1)) fun d => r g N * (c + 1) * d + ∑ n ∈ Finset.range (r g N), C n d

def CMFieldPropertiesRangeSumCondition : Prop := ∀ e C, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C →
  (∃ M C', ComputableCondition_2 M C' ∧ (Computable₂ C → ∀ g, Computable (C' g))) ∧
    (Computable e → Computable₂ C → ∃ M C', Computable M ∧ Computable₂ C' ∧ ComputableCondition_2 M C')

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

def mvPolynomialPolynomial_4 (a : FinInProof ν) (l : ν → ℤ) (i : ν) : ℂ := (l i : ℂ) + a.1 i

noncomputable def term (Ω : Matrix ν ν ℂ) (a : FinInProof ν) (l : ν → ℤ) : ℂ :=
  expInProof_3 (mvPolynomialPolynomial_4 a l ⬝ᵥ Ω *ᵥ mvPolynomialPolynomial_4 a l + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ explicitBounds_5 a.2)

omit [DecidableEq ν] in
theorem elimIdentity_8 (a : FinInProof ν) (j : Option ν) :
    elimInProof_18 Ω a j = ∑' l, j.elim 1 (mvPolynomialPolynomial_4 a l) * term Ω a l := rfl

omit [DecidableEq ν] in
theorem termEqExp (a : FinInProof ν) (l : ν → ℤ) : ‖term Ω a l‖ =
    Real.exp (-(Real.pi * ((fun i => (l i : ℝ) + a.1 i) ⬝ᵥ Ω.map im *ᵥ fun i =>
      (l i : ℝ) + a.1 i))) := by
  have e : mvPolynomialPolynomial_4 a l = explicitBounds_5 fun i => (l i : ℝ) + a.1 i := by
    funext i; simp [mvPolynomialPolynomial_4, explicitBounds_5]
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = explicitBounds_5 fun i => 2 * (l i : ℝ) + a.1 i := by
    funext i; simp [explicitBounds_5]
  rw [term, expIdentity_25, e, e', dotProductEq_4, add_im, ofReal_im, add_zero,
    dotProductGt, mulVecDotProductGt]

omit [DecidableEq ν] in
theorem expBound_24 (h : (Ω.map im).PosDef) (a : FinInProof ν) (R : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix ν ν ℂ,
    (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ l : ν → ℤ,
      Real.exp (R * ∑ i, |(l i : ℝ)|) * ‖term W a l‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨c, c0, hc⟩ := sumBound_14 h
  refine ⟨c / 2, by
    positivity, Real.exp ((|R| + 1) * ∑ i, |a.1 i| + (|R| + 1) ^ 2 / (4 * c)), fun W hW l => ?_⟩
  rw [termEqExp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  set x : ν → ℝ := fun i => (l i : ℝ) + a.1 i with hx
  have h1 := hc x
  have h2 : |x ⬝ᵥ (W.map im - Ω.map im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
    refine unfoldDotProduct _ _ fun i => ?_
    change |(W.map im - Ω.map im) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact unfoldDotProduct _ _ fun j => (abs_im_le_norm (W i j - Ω i j)).trans (hW i j)
  have h3 : ∑ i, |(l i : ℝ)| ≤ ∑ i, |x i| + ∑ i, |a.1 i| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simpa [hx] using abs_sub (x i) (a.1 i)
  have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [sub_mulVec, dotProduct_sub] at h2
  generalize ∑ i, |x i| = s at h1 h2 h3
  have h4 : (|R| + 1) * s - (|R| + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 := by
    have : 0 ≤ (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (|R| + 1) * s + (|R| + 1) ^ 2 / (4 * c) := by field_simp; ring
    linarith
  have h5 : c / 2 * s ^ 2 ≤ x ⬝ᵥ W.map im *ᵥ x := by nlinarith [(abs_le.1 h2).1]
  have h6Impl := mul_le_mul Real.two_le_pi h5 (by positivity) Real.pi_pos.le
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ |R| + 1 by positivity)
  have h8Impl := mul_le_mul_of_nonneg_right (le_abs_self R) t0
  linarith

omit [DecidableEq ν] in
theorem inrBound_2 (a : FinInProof ν) (m : List ν) : ∃ K : ℝ, ∀ l : ν → ℤ,
    ‖(m.map (mvPolynomialPolynomial_4 a l)).prod‖ ≤ K * Real.exp (m.length * ∑ i, |(l i : ℝ)|) := by
  induction m with
  | nil => exact ⟨1, by simp⟩
  | cons i m ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨(1 + |a.1 i|) * K, fun l => ?_⟩
    have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : |(l i : ℝ)| ≤ ∑ i, |(l i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(l i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := Real.add_one_le_exp (∑ i, |(l i : ℝ)|)
    have h3 : ‖mvPolynomialPolynomial_4 a l i‖ ≤ (1 + |a.1 i|) * Real.exp (∑ i, |(l i : ℝ)|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_intCast, norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (a.1 i)]
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, Nat.cast_succ,
      add_mul (m.length : ℝ), one_mul,
      Real.exp_add]
    exact (mul_le_mul h3 (hK l) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem summableGtProd (h : (Ω.map im).PosDef) (a : FinInProof ν) (m : List ν) :
    Summable fun l => ‖(m.map (mvPolynomialPolynomial_4 a l)).prod * term Ω a l‖ := by
  obtain ⟨K, hK⟩ := inrBound_2 a m
  obtain ⟨ε, ε0, K', hK'⟩ := expBound_24 h a m.length
  refine (expGt_3.mul_left (|K| * K')).of_nonneg_of_le (fun _ =>
    norm_nonneg _) fun l => ?_
  rw [norm_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK' Ω (fun i j => by
    simpa using ε0.le) l) (abs_nonneg K))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hK l).trans
    (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)) (norm_nonneg _)

theorem summableGtElim_2 (h : (Ω.map im).PosDef) (a : FinInProof ν) (j : Option ν) :
    Summable fun l => ‖j.elim 1 (mvPolynomialPolynomial_4 a l) * term Ω a l‖ := by
  simpa using summableGtProd h a j.toList |>.congr fun l => by cases j <;> simp

omit [DecidableEq ν] in
theorem elimIdentity_6 (h : Ω.IsSymm) (a : FinInProof ν) : elimInProof_18 Ω a none = expInProof_6 Ω a := by
  rw [elimIdentity_8, expInProof_6, expInProof_21, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : mvPolynomialPolynomial_4 a l = (fun i => (l i : ℂ)) + explicitBounds_5 a.1 := rfl
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = (fun i => (l i : ℂ)) + (fun i =>
    (l i : ℂ)) + explicitBounds_5 a.1 := by
    funext i; simp [explicitBounds_5, two_mul]
  rw [Option.elim_none, one_mul, term, ← expIdentity_4, e, e']
  simp only [explicitBounds_3, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
  rw [dotProductMulVecDotProductCommEq h (explicitBounds_5 a.1) (fun i => (l i : ℂ))]
  congr 1
  ring

omit [DecidableEq ν] in
theorem elimIdentity_73 (a : FinInProof ν) (l : (ν → ℤ) × (ν → ℤ)) (j : Option ν) :
    elimInProof_18 Ω (a + explicitBounds_2 l) j = expInProof_3 ((l.1 ⬝ᵥ l.2 : ℤ) + explicitBounds a
      (explicitBounds_2 l)) * elimInProof_18 Ω a j := by
  rw [elimIdentity_8, elimIdentity_8, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    j.elim 1 (mvPolynomialPolynomial_4 a n) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : mvPolynomialPolynomial_4 (a + explicitBounds_2 l) n = mvPolynomialPolynomial_4 a (n + l.1) := by
    funext i; simp [mvPolynomialPolynomial_4, explicitBounds_2]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + explicitBounds_2 l).1 i) ⬝ᵥ explicitBounds_5
    (a + explicitBounds_2 l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + explicitBounds a (explicitBounds_2 l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ explicitBounds_5 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, explicitBounds, explicitBounds_5, explicitBounds_2, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← expIdentity_4, ← add_assoc,
    expIdentity_4 _ (2 * _),
    expEqOne_3, mul_one, add_left_comm]

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.IsOpenInterPreimageIsOpenComplTheory ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem analyticOnNhdGtElim {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E}
    (hU : IsOpen U) {W : E → Matrix ν ν ℂ} (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U)
    (h : ∀ u ∈ U, ((W u).map im).PosDef) (a : FinInProof ν) (j : Option ν) :
      AnalyticOnNhd ℂ (fun u => elimInProof_18 (W u) a j) U := by
  simp only [elimIdentity_8]
  refine analyticOnNhdGtSum_2 hU (fun l =>
    DifferentiableOn.const_mul (differentiableExp.comp_differentiableOn ?_) _) fun u hu => ?_
  · simp only [dotProduct, mulVec]
    exact (DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul
      (DifferentiableOn.fun_sum fun j _ => (hW i j).mul_const _) _).add_const _
  · obtain ⟨ε, hε, K, hK⟩ := expBound_24 (h u hu) a j.toList.length
    obtain ⟨K', hK'⟩ := inrBound_2 a j.toList
    have h1 : ∀ᶠ x in 𝓝 u, ∀ i j, ‖W x i j - W u i j‖ ≤ ε := by
      simp only [Filter.eventually_all]
      intro i j
      filter_upwards [Metric.tendsto_nhds.1 ((hW i j).continuousOn.continuousAt
        (hU.mem_nhds hu)).tendsto ε hε]
        with x hx using ((dist_eq_norm _ _).symm.trans_lt hx).le
    refine ⟨fun l => |K'| * (K * Real.exp (-∑ i, |(l i : ℝ)|)),
      (expGt_3.mul_left _).mul_left _, ?_⟩
    filter_upwards [h1] with x hx l
    have h2 : ‖j.elim 1 (mvPolynomialPolynomial_4 a l)‖ ≤ |K'| * Real.exp (j.toList.length * ∑ i, |(l i : ℝ)|) :=
      (le_of_eq (by cases j <;> simp)).trans ((hK' l).trans (by gcongr; exact le_abs_self _))
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hK _ hx l) (abs_nonneg _)))

theorem hasDerivAtGtSum_4 {ι : Type} {c t : ι → ℂ} {u : ι →
    ℝ} {r : ℝ} (hr : 0 < r) (hu : Summable u)
    (hb : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) r, ‖expInProof_3 (s * c l) * t l‖ ≤ u l) :
    HasDerivAt (fun s => ∑' l, expInProof_3 (s * c l) * t l) (Real.pi * I * ∑' l, c l * t l) 0 := by
  have hd : ∀ l, DifferentiableOn ℂ (fun s => expInProof_3 (s * c l) * t l) (Metric.ball 0 r) := fun l =>
    ((differentiableExp.comp (by fun_prop)).mul_const _).differentiableOn
  have h1 := (differentiableOn_tsum_of_summable_norm hu hd Metric.isOpen_ball hb).differentiableAt
    (Metric.ball_mem_nhds 0 hr)
  have h2 := hasSum_deriv_of_summable_norm hu hd Metric.isOpen_ball hb (Metric.mem_ball_self hr)
  have h3 : ∀ l, deriv (fun s => expInProof_3 (s * c l) * t l) 0 = Real.pi * I * (c l * t l) :=
    fun l => by
    have := ((((hasDerivAt_id (0 : ℂ)).mul_const (c l)).const_mul (Real.pi * I)).cexp.mul_const
      (t l)).deriv
    simpa [expInProof_3, mul_assoc] using this
  simp only [h3] at h2
  rw [← tsum_mul_left, h2.tsum_eq]
  exact h1.hasDerivAt

theorem hasDerivAtGtElim_2 (h : (Ω.map im).PosDef) (D : Matrix ν ν ℂ) (a : FinInProof ν) :
    HasDerivAt (fun s : ℂ => elimInProof_18 (Ω + s • D) a none)
      (Real.pi * I * ∑' l, (mvPolynomialPolynomial_4 a l ⬝ᵥ D *ᵥ mvPolynomialPolynomial_4 a l) * term Ω a l) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := expBound_24 h a 0
  have e : ∀ (s : ℂ) l, term (Ω + s • D) a l = expInProof_3 (s * (mvPolynomialPolynomial_4 a l ⬝ᵥ D *ᵥ mvPolynomialPolynomial_4 a l)) * term
    Ω a l := fun s l => by
    rw [term, term, ← expIdentity_4, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : ν × ν, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [elimIdentity_8, Option.elim, one_mul, e]
  refine hasDerivAtGtSum_4 (div_pos hε h0) (expGt_3.mul_left K) fun l s hs =>
    ?_
  rw [mem_ball_zero_iff, lt_div_iff₀ h0] at hs
  simpa [e] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : ν × ν => ‖D p.1 p.2‖) (fun _ _ =>
      norm_nonneg _) (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.le) l

theorem termIdentity_6 (h : Ω.IsSymm) (c a : FinInProof ν) :
    expDifferentiable 1 c (expInProof_6 Ω) a =
    expInProof_3 (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a) * ∑' l,
      expInProof_3 (2 * (mvPolynomialPolynomial_4 c l ⬝ᵥ explicitBounds_3 Ω a)) * term Ω c l := by
  rw [expDifferentiable, ← elimIdentity_6 h, elimIdentity_8, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e₁ : mvPolynomialPolynomial_4 (a + c) l = explicitBounds_5 a.1 + mvPolynomialPolynomial_4 c l :=
    funext fun i => by simp [mvPolynomialPolynomial_4, explicitBounds_5]; ring
  have e₂ : ∀ b : FinInProof ν,
    (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • mvPolynomialPolynomial_4 b l - explicitBounds_5 b.1 := fun b =>
    funext fun i => by simp [mvPolynomialPolynomial_4, explicitBounds_5]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [Option.elim, one_mul, ← expIdentity_4, explicitBounds, explicitBounds_3, ofReal_sub,
    ← dotProductEq_4, ofReal_one,
    Prod.fst_add, Prod.snd_add, explicitBoundsIdentity_6, mulVec_add, add_dotProduct, dotProduct_add,
      two_smul, sub_dotProduct,
    dotProductMulVecDotProductCommEq h (explicitBounds_5 a.1) (mvPolynomialPolynomial_4 c l),
      dotProduct_comm (explicitBounds_5 c.2)]
  congr 1
  ring

theorem hasDerivAtGtMatrix (h : (Ω.map im).PosDef) (c : FinInProof ν) (z : ν → ℂ) :
    HasDerivAt (fun s : ℂ => ∑' l, expInProof_3 (s * (2 * (mvPolynomialPolynomial_4 c l ⬝ᵥ z))) * term Ω c l)
      (2 * Real.pi * I * ((fun i => elimInProof_18 Ω c (some i)) ⬝ᵥ z)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := expBound_24 h c (Real.pi * (2 * ‖z‖))
  have h1 := hasDerivAtGtSum_4 (c := fun l => 2 * (mvPolynomialPolynomial_4 c l ⬝ᵥ z)) (t := term Ω c) one_pos
    ((expGt_3.mul_left K).mul_left (Real.exp (Real.pi * (2 * ‖z‖) * ∑ i,
      |c.1 i|))) fun l s hs => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by
        simpa using hε.le) l) (Real.exp_pos _).le)
      rw [norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, expIdentity_25, ← mul_add,
        ← Finset.sum_add_distrib,
        mul_assoc, ← mul_neg]
      gcongr
      have h2 : ‖mvPolynomialPolynomial_4 c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, mul_comm, add_comm]
        exact mul_le_mul (norm_le_pi_norm z i) ((norm_add_le _ _).trans (by
          simp)) (norm_nonneg _) (norm_nonneg _)
      refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
      exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  convert h1 using 1
  have h3 : HasSum (fun l => ∑ i, mvPolynomialPolynomial_4 c l i * term Ω c l * z i) ((fun i =>
    elimInProof_18 Ω c (some i)) ⬝ᵥ z) :=
    hasSum_sum fun i _ => (summableGtElim_2 h c (some i)).of_norm.hasSum.mul_right _
  rw [← h3.tsum_eq, mul_comm 2, mul_right_comm _ 2, mul_assoc _ 2, ← tsum_mul_left (a := 2)]
  congr 2
  funext l
  rw [dotProduct, mul_assoc, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

theorem hasDerivAtGtElim (h : IsSymmPosDefCondition Ω) (c a : FinInProof ν) :
    HasDerivAt (fun t : ℝ => expDifferentiable 1 c (expInProof_6 Ω) (t • a))
    (2 * Real.pi * I * ((fun i => elimInProof_18 Ω c (some i)) ⬝ᵥ explicitBounds_3 Ω a)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => expInProof_3 (s * s * (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a))) 0
    0 := by
    simpa [expInProof_3] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const
      (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := HasDerivAt.comp_ofReal (z := 0) (h1.mul (hasDerivAtGtMatrix h.2 c (explicitBounds_3 Ω a)))
  convert h2 using 1
  · funext t
    simp only [termIdentity_6 h.1, smulFstSmulSndEq_2, Prod.smul_fst, explicitBoundsIdentity_4,
      smul_dotProduct, dotProduct_smul,
      smul_eq_mul, Pi.mul_apply, mul_assoc, mul_left_comm (t : ℂ) 2]
  · simp [expInProof_3]

end ExplicitAbelianVarieties

end
