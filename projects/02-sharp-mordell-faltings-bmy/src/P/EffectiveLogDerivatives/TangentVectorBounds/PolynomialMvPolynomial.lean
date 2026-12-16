import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveVojtaInequality.IteratedDerivatives.Count

noncomputable section

namespace Arithmetic.TangentVectorBounds

open AbcStatement NumberField MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

namespace NumberFieldFinrankCondition_286

variable {F : Type} [Field F]

lemma optionEquivLeftEqAeval_4 (w : Empty → F) (x : F) (R : MvPolynomial (Option Empty) ℤ) :
    (optionEquivLeft ℤ Empty R).eval₂ (aeval w).toRingHom x = aeval (fun _ => x) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [optionEquivLeft_apply, aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
    rw [← Polynomial.C_eq_intCast, Polynomial.eval₂_C, map_intCast]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    congr 1
    rcases i with _ | ⟨⟨⟩⟩
    simp [optionEquivLeft_apply]

lemma cEqCoeff_2 (c : MvPolynomial Empty ℤ) : c = C (c.coeff 0) := by
  ext m
  rw [Subsingleton.elim m 0, coeff_C, if_pos rfl]

lemma boundedDegreeEmptyLe {G : ℕ → ℕ} (hR : LangImpl.NumberFieldPolynomialCondition G) [NumberField F] (g : ℕ) (x : F)
    (h : Exceptional g fun _ : Fin 1 => x) : ht x ≤ G g := by
  obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hAevalIdentity_4, -⟩ := boundedDegree_2 (Fin 1) (Option Empty) g g H H
  set f : Fin 1 → Option Empty := fun _ => none
  have hopt := (boundedDegree_2 Empty Empty g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set R := optionEquivLeft ℤ Empty (rename f H)
  have hinj : Function.Injective f := fun a b _ => Subsingleton.elim a b
  have hR0Impl : R ≠ 0 := by
    intro h0
    apply hH0
    apply rename_injective f hinj
    rw [map_zero]
    exact (optionEquivLeft ℤ Empty).injective (by rw [map_zero]; exact h0)
  have hnz : ∃ k, aeval (fun e : Empty => e.elim : Empty → F) (R.coeff k) ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hR0Impl
    ext k : 1
    rw [Polynomial.coeff_zero]
    have hk := hc k
    rw [cEqCoeff_2 (R.coeff k), aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at hk
    rw [cEqCoeff_2 (R.coeff k), hk, map_zero]
  have logHeightLeFinrank : R.eval₂ (aeval (fun e : Empty => e.elim : Empty → F)).toRingHom x = 0 := by
    rw [optionEquivLeftEqAeval_4, aeval_rename]
    exact hAevalIdentity_5
  have := hR g F Empty (fun e => e.elim) x R (hopt _ (hAevalIdentity_4 boundedDegree_138 f)) hnz logHeightLeFinrank
  simpa using this

lemma cardLePow {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 2 * (2 * (g * (g + 1) * (g + 2))) + 1 ≤ G' g := by
  have hG := hL.1
  have a2 : g + 2 ≤ G^[2] g := hG.addLeMax 2 g
  have a0 : g ≤ G^[2] g := by omega
  have a1 : g + 1 ≤ G^[2] g := by omega
  have m1 : g * (g + 1) ≤ G^[3] g := hG.mulLeMax a0 a1
  have prodEqMul : g * (g + 1) * (g + 2) ≤ G^[4] g := hG.mulLeMax m1 (hG.up a2 (by norm_num))
  have h4 : 4 ≤ G^[4] g := by have := hG.addLeMax 4 g; omega
  have maxLeMaxRightMap : 4 * (g * (g + 1) * (g + 2)) ≤ G^[5] g := hG.mulLeMax h4 prodEqMul
  have h1 : 1 ≤ G^[5] g := by have := hG.addLeMax 5 g; omega
  have modelInProof : 4 * (g * (g + 1) * (g + 2)) + 1 ≤ G^[6] g := hG.add_memInProof maxLeMaxRightMap h1
  have := hL.le modelInProof (by norm_num)
  omega

lemma expBound_63 (g : ℕ) :
    Real.exp (g * (g + 1)) ^ (g + 2) ≤ 2 ^ (2 * (g * (g + 1) * (g + 2))) := by
  have h1 : Real.exp (g * (g + 1)) ^ (g + 2) = Real.exp 1 ^ (g * (g + 1) * (g + 2)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h4 : Real.exp 1 ≤ 4 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  rw [h1, pow_mul (2 : ℝ) 2]
  calc Real.exp 1 ^ (g * (g + 1) * (g + 2)) ≤ 4 ^ (g * (g + 1) * (g + 2)) := pow_le_pow_left₀ (Real.exp_pos 1).le h4 _
    _ = ((2 : ℝ) ^ 2) ^ (g * (g + 1) * (g + 2)) := by norm_num

lemma rangeDistinct_6 (p : Polynomial ℚ) (E : ℝ) (hE : 1 ≤ E) (hden : ∀ k, ((p.coeff k).den : ℝ) ≤ E)
    (hnum : ∀ k, |((p.coeff k).num : ℝ)| ≤ E) : ∃ (D : ℕ) (c : ℕ → ℤ), D ≠ 0 ∧
      (∀ k ∈ Finset.range (p.natDegree + 1), (c k : ℚ) = p.coeff k * D) ∧
      ∀ k ∈ Finset.range (p.natDegree + 1), |(c k : ℝ)| ≤ E ^ (p.natDegree + 2) := by
  obtain ⟨n, hn⟩ : ∃ n, n = p.natDegree := ⟨_, rfl⟩
  rw [← hn]
  obtain ⟨D, hD⟩ : ∃ D, D = ∏ j ∈ Finset.range (n + 1), (p.coeff j).den := ⟨_, rfl⟩
  have hdvd : ∀ k ∈ Finset.range (n + 1), (p.coeff k).den ∣ D := fun k hk => hD ▸ Finset.dvd_prod_of_mem _ hk
  have hDle : (D : ℝ) ≤ E ^ (n + 1) := by
    rw [hD, Nat.cast_prod]
    calc (∏ j ∈ Finset.range (n + 1), ((p.coeff j).den : ℝ)) ≤ ∏ _j ∈ Finset.range (n + 1), E :=
          Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => hden j
      _ = E ^ (n + 1) := by rw [Finset.prod_const, Finset.card_range]
  refine ⟨D, fun k => (p.coeff k).num * ((D / (p.coeff k).den : ℕ) : ℤ), ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [hD]
    exact Finset.prod_ne_zero_iff.2 fun j _ => (p.coeff j).den_ne_zero
  · rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (hdvd k hk) (Nat.cast_ne_zero.2 (p.coeff k).den_ne_zero)]
    conv_rhs => rw [← Rat.num_div_den (p.coeff k)]
    ring
  · have hq : ((D / (p.coeff k).den : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.div_le_self _ _
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
    calc |((p.coeff k).num : ℝ)| * ((D / (p.coeff k).den : ℕ) : ℝ) ≤ E * E ^ (n + 1) :=
          mul_le_mul (hnum k) (hq.trans hDle) (by positivity) (by positivity)
      _ = E ^ (n + 2) := by ring

def polynomialMvPolynomial_22 (n : ℕ) (c : ℕ → ℤ) : Polynomial (MvPolynomial Empty ℤ) :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (C (c k))

lemma coeffEqRange_3 (n : ℕ) (c : ℕ → ℤ) (j : ℕ) :
    (polynomialMvPolynomial_22 n c).coeff j = if j ∈ Finset.range (n + 1) then C (c j) else 0 := by
  simp [polynomialMvPolynomial_22, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]

lemma exceptionalGtX_3 {G G' : ℕ → ℕ} (hL : Lift G G') (hM : EffectiveLogDerivatives.mvPolynomialMatrix.NumberFieldMinpolyCondition) [NumberField F]
    (g : ℕ) (x : F) (hd : finrank ℚ F ≤ g) (hx : ht x ≤ g) : Exceptional (G' g) fun _ : Fin 1 => x := by
  have hn : (minpoly ℚ x).natDegree ≤ g := (minpoly.natDegree_le x).trans hd
  have hcoImpl : ∀ k, ht ((minpoly ℚ x).coeff k) ≤ g * (g + 1) := by
    intro k
    have h1 := hM F x k
    have hd' : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hd
    by_cases h0 : 0 ≤ ht x + 1
    · exact h1.trans (mul_le_mul hd' (by linarith) h0 (by positivity))
    · push_neg at h0
      exact h1.trans ((mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le).trans (by positivity))
  obtain ⟨D, c, hD0, hc, hcb⟩ := rangeDistinct_6 (minpoly ℚ x) (Real.exp (g * (g + 1)))
    (Real.one_le_exp (by positivity))
    (fun k => (UltrafilterLogDerivatives.SubmoduleMatrixFrameData.SiegelImpl.denLeExp _).trans (Real.exp_le_exp.2 (hcoImpl k)))
    (fun k => (UltrafilterLogDerivatives.SubmoduleMatrixFrameData.SiegelImpl.numLeExp_2 _).trans (Real.exp_le_exp.2 (hcoImpl k)))
  obtain ⟨n, hnd⟩ : ∃ n, n = (minpoly ℚ x).natDegree := ⟨_, rfl⟩
  rw [← hnd] at hn hc hcb
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * (g * (g + 1) * (g + 2)) := ⟨_, rfl⟩
  have key : ∀ k ∈ Finset.range (n + 1), (c k).natAbs ≤ 2 ^ B := by
    intro k hk
    have hr : ((c k).natAbs : ℝ) ≤ 2 ^ B := by
      rw [Nat.cast_natAbs, Int.cast_abs, hB]
      refine (hcb k hk).trans ((pow_le_pow_right₀
        (Real.one_le_exp (x := (g : ℝ) * (g + 1)) (by positivity)) (show n + 2 ≤ g + 2 by omega)).trans ?_)
      exact expBound_63 g
    exact_mod_cast hr
  have hgB : g ≤ B := by
    have : g ≤ g * ((g + 1) * (g + 2)) := Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at this
    omega
  obtain ⟨-, hzeroImpl, -, hC, -⟩ := boundedDegree_2 Empty Empty B B 0 0
  have hBoundedDegreeIdentity_14 := (boundedDegree_2 Empty Empty B B 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hQb : NatDegreeBoundedDegreeCondition B (polynomialMvPolynomial_22 n c) := by
    refine ⟨?_, fun j => ?_⟩
    · unfold polynomialMvPolynomial_22
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => (Polynomial.natDegree_monomial_le _).trans ?_
      rw [Finset.mem_range] at hk
      omega
    · rw [coeffEqRange_3]
      split_ifs with hj
      · exact hC _ (key j hj)
      · exact hzeroImpl
  obtain ⟨R, hR⟩ : ∃ R, R = (optionEquivLeft ℤ Empty).symm (polynomialMvPolynomial_22 n c) := ⟨_, rfl⟩
  have extInProof_16 : optionEquivLeft ℤ Empty R = polynomialMvPolynomial_22 n c := by rw [hR]; exact AlgEquiv.apply_symm_apply _ _
  have hRb : Bounded (2 * B + 1) R := hBoundedDegreeIdentity_14 R (by rw [extInProof_16]; exact hQb)
  obtain ⟨-, -, -, -, -, -, -, -, -, hAevalIdentity_4, -⟩ := boundedDegree_2 (Option Empty) (Fin 1) (2 * B + 1) 0 R R
  have hinj : Function.Injective fun _ : Option Empty => (0 : Fin 1) := by
    intro a b _
    rcases a with _ | ⟨⟨⟩⟩
    rcases b with _ | ⟨⟨⟩⟩
    rfl
  have hmem : n ∈ Finset.range (n + 1) := Finset.self_mem_range_succ n
  have hcnImpl : c n ≠ 0 := by
    intro h0
    have h1 := hc n hmem
    rw [h0, Int.cast_zero, hnd, (minpoly.monic (Algebra.IsIntegral.isIntegral x)).coeff_natDegree, one_mul] at h1
    exact hD0 (by exact_mod_cast h1.symm)
  have hAevalGtElim : polynomialMvPolynomial_22 n c ≠ 0 := by
    intro h0
    have := coeffEqRange_3 n c n
    rw [h0, Polynomial.coeff_zero, if_pos hmem, eq_comm, C_eq_zero] at this
    exact hcnImpl this
  have hH0 : rename (fun _ : Option Empty => (0 : Fin 1)) R ≠ 0 := by
    intro h0
    apply hAevalGtElim
    rw [← extInProof_16, (rename_injective _ hinj) (h0.trans (map_zero _).symm), map_zero]
  refine ⟨rename (fun _ : Option Empty => (0 : Fin 1)) R, hH0,
    (boundedDegree_2 (Fin 1) (Fin 1) (2 * B + 1) (G' g) (rename (fun _ : Option Empty => (0 : Fin 1)) R) 0).1 ?_
      (hAevalIdentity_4 hRb _), ?_⟩
  · have := cardLePow hL g
    omega
  · rw [aeval_rename]
    have h1 : aeval ((fun _ : Fin 1 => x) ∘ fun _ : Option Empty => (0 : Fin 1)) R =
        aeval (fun _ : Option Empty => x) R := rfl
    rw [h1, ← optionEquivLeftEqAeval_4 (fun e => e.elim), extInProof_16]
    simp only [polynomialMvPolynomial_22, Polynomial.eval₂_finset_sum, Polynomial.eval₂_monomial]
    have hP : Polynomial.aeval x (minpoly ℚ x) = 0 := minpoly.aeval ℚ x
    rw [Polynomial.aeval_eq_sum_range, ← hnd] at hP
    calc ∑ k ∈ Finset.range (n + 1), (aeval (fun e : Empty => e.elim : Empty → F)).toRingHom (C (c k)) * x ^ k
        = (D : F) * ∑ k ∈ Finset.range (n + 1), (minpoly ℚ x).coeff k • x ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, algebraMap_int_eq, eq_intCast,
            ← Rat.cast_intCast, hc k hk, Rat.smul_def, Rat.cast_mul, Rat.cast_natCast]
          ring
      _ = 0 := by rw [hP, mul_zero]

end NumberFieldFinrankCondition_286

theorem iterateOne : LiftLangCondition_6 := by
  intro hM G G' hL hR g F _ _ x
  refine ⟨fun hd hx => NumberFieldFinrankCondition_286.exceptionalGtX_3 hL hM g x hd hx, fun h => ?_⟩
  have h1 := NumberFieldFinrankCondition_286.boundedDegreeEmptyLe hR g x h
  have hle : G g ≤ G' g := hL.le (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  exact h1.trans (by exact_mod_cast hle)

end Arithmetic.TangentVectorBounds
