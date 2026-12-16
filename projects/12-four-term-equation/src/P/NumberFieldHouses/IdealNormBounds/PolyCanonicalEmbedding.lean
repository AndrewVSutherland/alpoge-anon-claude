module
public import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg

@[expose] public section

noncomputable section
namespace Arithmetic.modularFormCard
open MvPolynomial NumberField
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex mulMemBall)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def MonomialTotalDegreeCondition (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def Bd (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem mvPolynomialInProof_596 (x : σ) : MonomialTotalDegreeCondition (X x : MvPolynomial σ ℤ) 1 := ⟨⟨_, rfl⟩, by simp⟩
theorem mvPolynomialInProof_621 : MonomialTotalDegreeCondition (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem MonomialTotalDegreeCondition.mono (hf : MonomialTotalDegreeCondition f n) (h : n ≤ n') : MonomialTotalDegreeCondition f n' := ⟨hf.1, hf.2.trans h⟩
theorem MonomialTotalDegreeCondition.mul (hf : MonomialTotalDegreeCondition f n) (hg : MonomialTotalDegreeCondition g n') : MonomialTotalDegreeCondition (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem MonomialTotalDegreeCondition.pow (hf : MonomialTotalDegreeCondition f n) (e : ℕ) : MonomialTotalDegreeCondition (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact mvPolynomialInProof_621
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem prodMemCard_4 {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ t, MonomialTotalDegreeCondition (F i) n) :
    MonomialTotalDegreeCondition (∏ i ∈ t, F i) (t.card * n) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact mvPolynomialInProof_621
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem MonomialTotalDegreeCondition.valuationLePow (hf : MonomialTotalDegreeCondition f n) (h : n ≤ n') : Bd f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem Bd.intermediateFieldGt (hf : Bd f n c) (hg : Bd g n c') : Bd (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem Bd.mono (hf : Bd f n c) (h : c ≤ c') : Bd f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly

theorem univMvPolynomial {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) : MonomialTotalDegreeCondition (finrankEqSubmodule r v) ((r ^ 2 + 1) * r ^ 2) := by
  have := prodMemCard_4 (n := r ^ 2) Finset.univ (F := fun j => (X (LtImpl.u v j) : MvPolynomial (LtImpl r) ℤ) ^ ex r j)
    fun j _ => ((mvPolynomialInProof_596 _).pow _).mono (by rw [mul_one]; exact (mulMemBall hr j).2)
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem mvPolynomialInProof_919 {r : ℕ} (hr : 1 ≤ r) : MonomialTotalDegreeCondition (mvPolynomialInProof_4 r) (3 * ((r ^ 2 + 1) * r ^ 2)) := by
  have := prodMemCard_4 (n := (r ^ 2 + 1) * r ^ 2) Finset.univ
    (F := fun v : Fin 3 => ∏ j, (X (LtImpl.u v j) : MvPolynomial (LtImpl r) ℤ) ^ (ex r j - 1)) fun v _ => by
      have := prodMemCard_4 (n := r ^ 2) Finset.univ
        (F := fun j => (X (LtImpl.u v j) : MvPolynomial (LtImpl r) ℤ) ^ (ex r j - 1))
        fun j _ => ((mvPolynomialInProof_596 _).pow _).mono (by rw [mul_one]; exact (Nat.sub_le _ _).trans (mulMemBall hr j).2)
      rwa [Finset.card_univ, Fintype.card_fin] at this
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem relInProof_5 {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) : Bd (rel r i) (6 * r ^ 4) 3 := by
  have hr1 : 1 ≤ r := by omega
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by nlinarith
  have hP : (r ^ 2 + 1) * r ^ 2 = r ^ 4 + r ^ 2 := by ring
  have finrankEqSubmodule := fun v => hP ▸ univMvPolynomial hr1 v
  have genIdentity := hP ▸ mvPolynomialInProof_919 hr1
  have x := fun y : LtImpl r => mvPolynomialInProof_596 y
  have submoduleInProof_41 := fun y : LtImpl r => (x y).valuationLePow (n' := 6 * r ^ 4) (by omega)
  fin_cases i
  · have := ((submoduleInProof_41 LtImpl.aevalEqCoeff).intermediateFieldGt (((finrankEqSubmodule 0).mul ((finrankEqSubmodule 2).mul (x (LtImpl.q 1)))).valuationLePow (by omega))).intermediateFieldGt
      (((finrankEqSubmodule 0).mul ((((x LtImpl.eighthPowerDifference).pow r).mul (finrankEqSubmodule 1)).mul (x (LtImpl.q 2)))).valuationLePow (by omega))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.zero_eta, Matrix.cons_val_zero]
    ring
  · have := (submoduleInProof_41 LtImpl.b0Impl).intermediateFieldGt ((((finrankEqSubmodule 1).mul ((finrankEqSubmodule 2).mul (x (LtImpl.q 0)))).valuationLePow (n' := 6 * r ^ 4) (by omega)).intermediateFieldGt
      (((finrankEqSubmodule 1).mul ((((x LtImpl.coeffGt).pow r).mul (finrankEqSubmodule 0)).mul (x (LtImpl.q 2)))).valuationLePow (by omega)))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · exact ((submoduleInProof_41 LtImpl.a).intermediateFieldGt ((((x LtImpl.coeffGt).pow r).mul (x LtImpl.aevalEqCoeff)).valuationLePow (by omega))).mono (by norm_num)
  · exact ((submoduleInProof_41 LtImpl.b).intermediateFieldGt ((((x LtImpl.eighthPowerDifference).pow r).mul (x LtImpl.b0Impl)).valuationLePow (by omega))).mono (by norm_num)
  · have := ((submoduleInProof_41 LtImpl.c).intermediateFieldGt (submoduleInProof_41 LtImpl.a)).intermediateFieldGt (submoduleInProof_41 LtImpl.b)
    rw [sub_sub] at this
    exact this
  · have := ((submoduleInProof_41 LtImpl.m).intermediateFieldGt (((x LtImpl.s).mul (x LtImpl.b)).valuationLePow (by omega))).intermediateFieldGt (((x LtImpl.t).mul (x LtImpl.a)).valuationLePow (by omega))
    rw [sub_sub] at this
    exact this
  · exact ((submoduleInProof_41 LtImpl.maxLeRange).intermediateFieldGt (genIdentity.valuationLePow (by omega))).mono (by norm_num)

section Field
variable {F : Type} [Field F] [NumberField F]

theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)
theorem valueNonneg_15 (x : ℤ) : 0 ≤ intLogHeight x := Real.log_nonneg (le_max_left _ _)
theorem oneBound_5 (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr
  linarith

theorem arithmeticBound (x y : ℤ) : intLogHeight (x * y) ≤ intLogHeight x + intLogHeight y := by
  unfold intLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem normLeHouse_2 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem normLeFinrank (x : 𝓞 F) : intLogHeight (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * varLocalHeight x := by
  unfold intLogHeight varLocalHeight
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ((normLeHouse_2 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem logHeightEqLog_2 {c : ℤ} (hc : |c| ≤ 3) : varLocalHeight (c : 𝓞 F) ≤ 2 := by
  have h1 : house (((c : 𝓞 F)) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : (canonicalEmbedding F (((c : 𝓞 F)) : F)) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house (((c : 𝓞 F)) : F)) by positivity)
  have h3 : max 1 (house (((c : 𝓞 F)) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold varLocalHeight
  linarith
end Field

end Arithmetic.modularFormCard
