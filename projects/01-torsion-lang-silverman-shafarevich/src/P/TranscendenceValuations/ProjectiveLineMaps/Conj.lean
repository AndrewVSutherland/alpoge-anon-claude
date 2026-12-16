import P.TranscendenceValuations.ProjectiveLineMaps.Mono

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics
namespace M
open Polynomial ProjectiveLineDynamics.mvPolynomialInProof_2 Filter Topology Height
open scoped Classical

variable {K : Type} [Field K] {de : ℕ}

theorem isHomogeneousInProof_61 (M : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    (linearForm M i).IsHomogeneous 1 := by
  unfold linearForm
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ _

theorem mvPolynomialBind_2 (M : Matrix (Fin 2) (Fin 2) K) {P : MvPolynomial (Fin 2) K}
    (hP : P.IsHomogeneous de) : (MvPolynomial.bind₁ (linearForm M) P).IsHomogeneous de := by
  have := hP.aeval (linearForm M) (isHomogeneousInProof_61 M)
  rwa [one_mul] at this

theorem isHomogeneousInProof_71 (u : GL (Fin 2) K) (f : ProjectiveLineEndomorphism K de) (i : Fin 2) :
    (conjugateForms u f.F f.G i).IsHomogeneous de :=
  ((mvPolynomialBind_2 _ f.isHomogeneous_F).C_mul _).add ((mvPolynomialBind_2 _ f.isHomogeneous_G).C_mul _)

theorem mvPolynomialIdentity_595 {Ω : Type*} [CommRing Ω] [Algebra K Ω] (M : Matrix (Fin 2) (Fin 2) K)
    (P : MvPolynomial (Fin 2) K) (v : Fin 2 → Ω) :
    MvPolynomial.aeval v (MvPolynomial.bind₁ (linearForm M) P) =
      MvPolynomial.aeval (((algebraMap K Ω).mapMatrix M).mulVec v) P := by
  have hw : (fun i => MvPolynomial.aeval v (linearForm M i)) =
      ((algebraMap K Ω).mapMatrix M).mulVec v := by
    funext i
    simp [linearForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [MvPolynomial.aeval_bind₁, hw]

theorem mvPolynomialIdentity_556 (M : Matrix (Fin 2) (Fin 2) K) (P : MvPolynomial (Fin 2) K)
    (w : Fin 2 → K) :
    MvPolynomial.eval w (MvPolynomial.bind₁ (linearForm M) P) = MvPolynomial.eval (M.mulVec w) P := by
  have hw : (fun i => MvPolynomial.eval₂Hom (RingHom.id K) w (linearForm M i)) = M.mulVec w := by
    funext i
    simp [linearForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change MvPolynomial.eval₂Hom (RingHom.id K) w (MvPolynomial.bind₁ (linearForm M) P) =
    MvPolynomial.eval₂Hom (RingHom.id K) (M.mulVec w) P
  rw [MvPolynomial.eval₂Hom_bind₁, hw]

theorem mvPolynomialEqMatrix_5 (u : GL (Fin 2) K) (f : ProjectiveLineEndomorphism K de) (w : Fin 2 → K) (i : Fin 2) :
    MvPolynomial.eval w (conjugateForms u f.F f.G i) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec
        (f.arithmeticActionImpl (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec w)) i := by
  simp [conjugateForms, mvPolynomialIdentity_556, ProjectiveLineEndomorphism.arithmeticActionImpl, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem mvPolynomialEqAlgebraMap_22 (u : GL (Fin 2) K) (f : ProjectiveLineEndomorphism K de) (v : Fin 2 → AlgebraicClosure K)
    (i : Fin 2) :
    MvPolynomial.aeval v (conjugateForms u f.F f.G i) =
      ((algebraMap K (AlgebraicClosure K)).mapMatrix (u : Matrix (Fin 2) (Fin 2) K)).mulVec
        ![MvPolynomial.aeval (((algebraMap K (AlgebraicClosure K)).mapMatrix
            ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).mulVec v) f.F,
          MvPolynomial.aeval (((algebraMap K (AlgebraicClosure K)).mapMatrix
            ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).mulVec v) f.G] i := by
  rw [conjugateForms, map_add, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
    mvPolynomialIdentity_595, mvPolynomialIdentity_595]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem zModNeZero_4 {Ω : Type*} [Field Ω] (A B : Matrix (Fin 2) (Fin 2) Ω) (h : B * A = 1)
    (z : Fin 2 → Ω) (hz : z ≠ 0) : A.mulVec z ≠ 0 := by
  intro h0
  apply hz
  rw [← Matrix.one_mulVec z, ← h, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

theorem mulVecDistinct {Ω : Type*} [Field Ω] (A B : Matrix (Fin 2) (Fin 2) Ω) (h : B * A = 1)
    (z : Fin 2 → Ω) (hz : z ≠ 0) : A.mulVec z 0 ≠ 0 ∨ A.mulVec z 1 ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  apply zModNeZero_4 A B h z hz
  funext i
  fin_cases i
  · simpa using hc.1
  · simpa using hc.2

theorem mvPolynomialDistinct_31 (u : GL (Fin 2) K) (f : ProjectiveLineEndomorphism K de) (v : Fin 2 → AlgebraicClosure K)
    (hvImpl : v ≠ 0) : MvPolynomial.aeval v (conjugateForms u f.F f.G 0) ≠ 0 ∨
      MvPolynomial.aeval v (conjugateForms u f.F f.G 1) ≠ 0 := by
  rw [mvPolynomialEqAlgebraMap_22, mvPolynomialEqAlgebraMap_22]
  apply mulVecDistinct _ ((algebraMap K (AlgebraicClosure K)).mapMatrix
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) (by rw [← map_mul, Units.inv_mul, map_one])
  intro h0
  have hw := zModNeZero_4 ((algebraMap K (AlgebraicClosure K)).mapMatrix
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K))
    ((algebraMap K (AlgebraicClosure K)).mapMatrix (u : Matrix (Fin 2) (Fin 2) K))
    (by rw [← map_mul, Units.mul_inv, map_one]) v hvImpl
  rcases f.no_common_zero _ hw with h | h
  · exact h (by simpa using congrFun h0 0)
  · exact h (by simpa using congrFun h0 1)

def conj (f : ProjectiveLineEndomorphism K de) (u : GL (Fin 2) K) : ProjectiveLineEndomorphism K de where
  F := conjugateForms u f.F f.G 0
  G := conjugateForms u f.F f.G 1
  isHomogeneous_F := isHomogeneousInProof_71 u f 0
  isHomogeneous_G := isHomogeneousInProof_71 u f 1
  no_common_zero v hvImpl := mvPolynomialDistinct_31 u f v hvImpl

theorem conjEqMatrix (f : ProjectiveLineEndomorphism K de) (u : GL (Fin 2) K) (w : Fin 2 → K) :
    (conj f u).arithmeticActionImpl w = (u : Matrix (Fin 2) (Fin 2) K).mulVec
      (f.arithmeticActionImpl (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec w)) := by
  funext i
  fin_cases i
  · exact mvPolynomialEqMatrix_5 u f w 0
  · exact mvPolynomialEqMatrix_5 u f w 1

theorem conjEqMatrix_2 (f : ProjectiveLineEndomorphism K de) (u : GL (Fin 2) K) (v : Fin 2 → K) :
    (conj f u).arithmeticActionImpl ((u : Matrix (Fin 2) (Fin 2) K).mulVec v) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec (f.arithmeticActionImpl v) := by
  rw [conjEqMatrix, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

theorem conjEqMatrix_3 (f : ProjectiveLineEndomorphism K de) (u : GL (Fin 2) K) (v : Fin 2 → K) (n : ℕ) :
    (conj f u).arithmeticActionImpl^[n] ((u : Matrix (Fin 2) (Fin 2) K).mulVec v) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec (f.arithmeticActionImpl^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, conjEqMatrix_2, ← Function.iterate_succ_apply' f.arithmeticActionImpl]

theorem conjEqMul_4 [Infinite K] (f : ProjectiveLineEndomorphism K de) (u u' : GL (Fin 2) K) :
    conjugateForms u' (conj f u).F (conj f u).G = conjugateForms (u' * u) f.F f.G := by
  funext i
  apply MvPolynomial.funext
  intro w
  rw [mvPolynomialEqMatrix_5 u' (conj f u) w i, mvPolynomialEqMatrix_5 (u' * u) f w i]
  simp only [conjEqMatrix, Matrix.mulVec_mulVec, mul_inv_rev, Units.val_mul]

section NF
variable [NumberField K]

theorem sizeIdentity_19 (f : ProjectiveLineEndomorphism K de) (u : GL (Fin 2) K) : size (conj f u) = size f := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hi : (⨅ w : GL (Fin 2) K, formsHeight de (conjugateForms w (conj f u).F (conj f u).G)) =
      ⨅ w : GL (Fin 2) K, formsHeight de (conjugateForms w f.F f.G) := by
    simp_rw [conjEqMul_4]
    exact (Equiv.mulRight u).iInf_comp (g := fun w => formsHeight de (conjugateForms w f.F f.G))
  unfold size
  rw [hi]

theorem conjEqFinrank (f : ProjectiveLineEndomorphism K de) (u : GL (Fin 2) K) :
    logHeightLeFinrank_2 (conj f u) = Module.finrank ℚ K + formsHeight de (conjugateForms u f.F f.G) := by
  have : (![(conj f u).F, (conj f u).G] : Fin 2 → MvPolynomial (Fin 2) K) = conjugateForms u f.F f.G := by
    funext i; fin_cases i <;> rfl
  unfold logHeightLeFinrank_2
  rw [this]

theorem logHeightLeTotalWeight_8 (A : Matrix (Fin 2) (Fin 2) K) (x : Fin 2 → K) :
    logHeight (A.mulVec x) ≤ (totalWeight K : ℝ) * Real.log (Nat.card (Fin 2)) +
      logHeight (fun p : Fin 2 × Fin 2 => A p.1 p.2) + logHeight x :=
  logHeight_linearMap_apply_le (fun p : Fin 2 × Fin 2 => A p.1 p.2) x

theorem logHeightLeC_2 (A B : Matrix (Fin 2) (Fin 2) K) (hBA : B * A = 1) :
    ∃ C : ℝ, ∀ x : Fin 2 → K, |logHeight (A.mulVec x) - logHeight x| ≤ C := by
  refine ⟨(totalWeight K : ℝ) * Real.log (Nat.card (Fin 2)) +
    logHeight (fun p : Fin 2 × Fin 2 => A p.1 p.2) +
    logHeight (fun p : Fin 2 × Fin 2 => B p.1 p.2), fun x => ?_⟩
  have h1 := logHeightLeTotalWeight_8 A x
  have h2 := logHeightLeTotalWeight_8 B (A.mulVec x)
  rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at h2
  have n1 := logHeight_nonneg (fun p : Fin 2 × Fin 2 => A p.1 p.2)
  have n2Impl := logHeight_nonneg (fun p : Fin 2 × Fin 2 => B p.1 p.2)
  rw [abs_sub_le_iff]
  constructor <;> linarith

end NF

theorem conjSizeIdentity (hM3 : mvPolynomialInProof_2.M3Impl) : mvPolynomialInProof_2.NumberFieldValuationCondition := by
  intro de hde K _ _ f u
  refine ⟨conj f u, conjEqFinrank f u, sizeIdentity_19 f u, fun v => ⟨conjEqMatrix_2 f u v, fun hv0Impl => ?_⟩⟩
  obtain ⟨C, -, hC⟩ := hM3 de hde
  have ht := (hC K f v hv0Impl).1
  obtain ⟨B, hB⟩ := logHeightLeC_2 (u : Matrix (Fin 2) (Fin 2) K)
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) (Units.inv_mul u)
  have hDeBound : (1 : ℝ) < de := by
    have : 1 < de := by omega
    exact_mod_cast this
  have hpowImpl : Tendsto (fun n : ℕ => (de : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hDeBound
  have h0 : Tendsto (fun n : ℕ =>
      logHeight ((u : Matrix (Fin 2) (Fin 2) K).mulVec (f.arithmeticActionImpl^[n] v)) / (de : ℝ) ^ n -
        logHeight (f.arithmeticActionImpl^[n] v) / (de : ℝ) ^ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) ((tendsto_const_nhds : Tendsto (fun _ : ℕ => B) atTop (𝓝 B)).div_atTop hpowImpl)
    have hp : (0 : ℝ) < (de : ℝ) ^ n := pow_pos (by linarith) n
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hB _) hp.le
  have h2 := ht.add h0
  rw [add_zero] at h2
  have h3 : Tendsto (fun n : ℕ => logHeight ((conj f u).arithmeticActionImpl^[n]
      ((u : Matrix (Fin 2) (Fin 2) K).mulVec v)) / (de : ℝ) ^ n) atTop (𝓝 (hvImpl f v)) := by
    refine h2.congr (fun n => ?_)
    rw [conjEqMatrix_3]
    ring
  exact h3.limUnder_eq

theorem mvPolynomialModel_2 : mvPolynomialInProof_2.modelInProof_2 → mvPolynomialInProof_2.M3Impl → mvPolynomialInProof_2.NumberFieldValuationCondition := fun _ h => conjSizeIdentity h

end M
end ProjectiveLineDynamics
