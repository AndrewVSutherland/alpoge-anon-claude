module
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.LangCondition
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.LeadingCoeffPolynomial
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.HeightBound
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

namespace Arithmetic.V.BoundedDegreeImpl.ExplicitInequalitiesImpl

open AbcStatement NumberField Height Module Arithmetic.V.EffectiveForm

namespace LangCondition

theorem addBound_743 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : (g + 1) * G g + 1 ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, harith, -⟩ := iterateSuccPos G hG.1
  have h1 : g + 1 ≤ G^[1] g := by simpa using hlt g
  have h2 : G g ≤ G^[1] g := by simp
  have h3 : (g + 1) * G g ≤ G^[2] g := (harith 1 g _ _ h1 h2).2.1
  have h4 : 1 ≤ G^[2] g := by
    show 1 ≤ G (G g)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt _)
  exact (harith 2 g _ _ h3 h4).1.trans ((hmono 3 99 g g (by norm_num) le_rfl).trans (hG.2 g))

theorem logHeightLeNatDegree {F : Type} [Field F] [NumberField F] (p : Polynomial F) (hp : p ≠ 0) :
    logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) ≤
      ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) := by
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hsmulImpl : logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) =
      logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) := by
    rw [← logHeight_smul_eq_logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) (inv_ne_zero hl)]
    congr 1
    funext e
    simp [div_eq_inv_mul]
  rw [hsmulImpl, ← logHeight_comp_equiv Fin.revPerm]
  have honeImpl : ((fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) ∘ Fin.revPerm) 0 = 1 := by
    simp [Polynomial.coeff_natDegree, hl]
  refine (Arithmetic.V.BoundedDegreeImpl.heightBound_6 F _ honeImpl).trans (le_of_eq ?_)
  exact Equiv.sum_comp Fin.revPerm (fun e : Fin (p.natDegree + 1) => logHeight₁ (p.coeff e / p.leadingCoeff))

end LangCondition

open LangCondition in
theorem hliftHquot : LangCondition := by
  intro G G' hlift hquot g F τ _ _ _ w x R hR ⟨k, hk⟩ hx
  obtain ⟨p, hSpanIdentity⟩ : ∃ p : Polynomial F, p = R.map (MvPolynomial.aeval w).toRingHom := ⟨_, rfl⟩
  have hcoeff : ∀ j, p.coeff j = MvPolynomial.aeval w (R.coeff j) := fun j => by
    rw [hSpanIdentity, Polynomial.coeff_map]
    rfl
  have hp : p ≠ 0 := fun h => hk (by rw [← hcoeff, h, Polynomial.coeff_zero])
  have hpx : p.eval x = 0 := by
    rw [hSpanIdentity, Polynomial.eval_map]
    exact hx
  have hdegImpl : p.natDegree ≤ g := by
    rw [hSpanIdentity]
    exact Polynomial.natDegree_map_le.trans hR.1
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hS : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) hd.le
  have hcoefImpl : ∀ j, logHeight₁ (p.coeff j / p.leadingCoeff) ≤
      finrank ℚ F * (G g * (1 + ∑ l, ht (w l))) := by
    intro j
    have hlead : p.coeff p.natDegree = p.leadingCoeff := rfl
    have hQ : QuotOfSize g w (p.coeff j / p.leadingCoeff) := by
      refine ⟨R.coeff j, R.coeff p.natDegree, hR.2 j, hR.2 _, ?_, ?_⟩
      · rw [← hcoeff, hlead]
        exact hl
      · rw [← hcoeff, ← hcoeff, hlead]
        field_simp
    have h := hquot g F τ w _ hQ
    have h' : logHeight₁ (p.coeff j / p.leadingCoeff) / (finrank ℚ F : ℝ) ≤ G g * (1 + ∑ l, ht (w l)) := h
    rw [div_le_iff₀ hd] at h'
    exact h'.trans (le_of_eq (by ring))
  have hsum : ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) ≤
      (g + 1) * (finrank ℚ F * (G g * (1 + ∑ l, ht (w l)))) := by
    have hnn : (0 : ℝ) ≤ finrank ℚ F * (G g * (1 + ∑ l, ht (w l))) := by positivity
    calc ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff)
        ≤ ∑ _e : Fin (p.natDegree + 1), (finrank ℚ F : ℝ) * (G g * (1 + ∑ l, ht (w l))) :=
          Finset.sum_le_sum fun e _ => hcoefImpl e
      _ = (p.natDegree + 1) * (finrank ℚ F * (G g * (1 + ∑ l, ht (w l)))) := by simp
      _ ≤ (g + 1) * (finrank ℚ F * (G g * (1 + ∑ l, ht (w l)))) := by
          gcongr
  have oneLeExpExp := Arithmetic.V.BoundedDegreeImpl.leadingCoeffPolynomial F p x hp hpx
  have hCoeffsIdentity := logHeightLeNatDegree p hp
  have differentiableOnEqExp : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hc : ((g : ℝ) + 1) * G g + 1 ≤ G' g := by exact_mod_cast addBound_743 hlift g
  show logHeight₁ x / (finrank ℚ F : ℝ) ≤ _
  rw [div_le_iff₀ hd]
  have hFinrankIdentity_3 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F * (1 + ∑ l, ht (w l)) :=
    mul_le_mul_of_nonneg_left (by linarith) hd.le
  calc logHeight₁ x
      ≤ (g + 1) * (finrank ℚ F * (G g * (1 + ∑ l, ht (w l)))) + finrank ℚ F * (1 + ∑ l, ht (w l)) := by
        linarith
    _ = (((g : ℝ) + 1) * G g + 1) * (1 + ∑ l, ht (w l)) * finrank ℚ F := by ring
    _ ≤ G' g * (1 + ∑ l, ht (w l)) * finrank ℚ F :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by linarith)) hd.le

end Arithmetic.V.BoundedDegreeImpl.ExplicitInequalitiesImpl
