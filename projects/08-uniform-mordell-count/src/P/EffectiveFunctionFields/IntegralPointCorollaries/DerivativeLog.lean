module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.ElimDerivative
import P.EffectiveFunctionFields.IntegralPointCorollaries.AddEqLog
import P.EffectiveFunctionFields.IntegralPointCorollaries.AlgebraMapIdentity
import P.EffectiveFunctionFields.IntegralPointCorollaries.MulIdentity

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves

private lemma addIdentity_1195 (x y : ℤ) (i : Fin 4) :
    elimInProof_73 x y ((![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) i) =
      ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) := by
  fin_cases i <;> simp [elimInProof_73]

private lemma derivativeIdentity_44 (n : ℕ) (φ : ℤ[X]) (x y : ℤ)
    (hSingleIdentity : ((mvPolynomialIteratedPreimage (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0) (i : Fin 4) :
    matrixDet_3 (elimInProof_73 x y) (elimDerivative n φ x y)
        (fun _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) i) =
      1 / ((mvPolynomialIteratedPreimage (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) *
        ![((mvPolynomialIteratedPreimage (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / x, -((mvPolynomialIteratedPreimage (n - 1) (derivative φ) x y : ℤ) : ℚ) / y,
      ((mvPolynomialIteratedPreimage (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / (x + 1),
      -((mvPolynomialIteratedPreimage (n - 1) (derivative φ) x y : ℤ) : ℚ) / (y + 1)] i := by
  fin_cases i <;> simp [matrixDet_3, Matrix.det_unique, elimInProof_73, elimDerivative] at hSingleIdentity ⊢ <;> field_simp

theorem derivativeLog {n : ℕ} (hn : 1 ≤ n) {φ : ℤ[X]} {m x y R : ℤ} {B E : ℝ} (hm : m ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (heq : mvPolynomialIteratedPreimage n φ x y = m)
    (hSingleIdentity : mvPolynomialIteratedPreimage (n - 1) (n • φ - X * derivative φ) x y ≠ 0) (hR : R ≠ 0)
    (hdivImpl : ∀ q : ℤ, q ∣ mvPolynomialIteratedPreimage (n - 1) (derivative φ) x y → q ∣ mvPolynomialIteratedPreimage (n - 1) (n • φ - X * derivative φ) x y → q ∣ R)
    (evalPderiv_4 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |((mvPolynomialIteratedPreimage (n - 1) (derivative φ) x y : ℤ) : ℝ)|
      |((mvPolynomialIteratedPreimage (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℝ)|)
    (finsuppSingle_53 : ValuationAevalCondition (elimCoeff_4 n φ m) (elimInProof_73 x y) (elimDerivative n φ x y) E) :
    ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤ E := by
  classical
  have hAddEqC : x * mvPolynomialIteratedPreimage (n - 1) (derivative φ) x y + y * mvPolynomialIteratedPreimage (n - 1) (n • φ - X * derivative φ) x y =
      (n : ℤ) * m := by
    rw [derivativeEqMul hn, heq]
  obtain ⟨a, b, ha, hb, hunit, hle⟩ := addEqLog_3 hn hx hy hR hAddEqC hdivImpl evalPderiv_4
  have hDerivativeDistinct_6 : ((mvPolynomialIteratedPreimage (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hSingleIdentity
  have hc : 1 / ((mvPolynomialIteratedPreimage (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := one_div_ne_zero hDerivativeDistinct_6
  have hJImpl := finsuppSingle_53 (fun v _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (a v))
    (fun w _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (b w))
    (fun v => by rw [derivativeIdentity_44 n φ x y hDerivativeDistinct_6]; exact mul_ne_zero hc (ha v))
    (fun w => by rw [derivativeIdentity_44 n φ x y hDerivativeDistinct_6]; exact mul_ne_zero hc (hb w))
  have hfin : ∀ w : FinitePlace ℚ, ¬ ((∀ j, elimCoeff_4 n φ m j ≠ 0 → w (elimCoeff_4 n φ m j) = 1) ∧
      ∃ _ : Unit, w (elimInProof_73 x y ((![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (b w))) ≠ 1) := by
    rintro w ⟨hallImpl, -, hs⟩
    apply hs
    rw [addIdentity_1195]
    refine hunit w ?_
    have hm1 : w (m : ℚ) = 1 := by simpa [elimCoeff_4] using hallImpl (.inr 0) (by simpa [elimCoeff_4] using hm)
    have hn1 : w (n : ℚ) = 1 := by
      simpa [elimCoeff_4] using hallImpl (.inr 1) (by simp [elimCoeff_4]; omega)
    push_cast
    rw [map_mul, hn1, hm1, one_mul]
  simp only [hfin, derivativeIdentity_44 n φ x y hDerivativeDistinct_6, ite_false, sub_zero] at hJImpl
  have hrange : (Set.range fun w : FinitePlace ℚ => ![((mvPolynomialIteratedPreimage (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / x, -((mvPolynomialIteratedPreimage (n - 1) (derivative φ) x y : ℤ) : ℚ) / y,
      ((mvPolynomialIteratedPreimage (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / (x + 1),
      -((mvPolynomialIteratedPreimage (n - 1) (derivative φ) x y : ℤ) : ℚ) / (y + 1)] (b w)).Finite :=
    (Set.finite_range _).subset (by rintro _ ⟨w, rfl⟩; exact ⟨b w, rfl⟩)
  have hsum := mulIdentity_657 hc _ _ ha hb hrange
  rw [infinitePlaceMult_5, Module.finrank_self, Nat.cast_one, div_one] at hsum
  linarith

end Corollaries.Integral
