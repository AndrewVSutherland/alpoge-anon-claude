module
public import P.ThetaIntegralModels.SiegelModularForms.InfG
public import P.ThetaIntegralModels.KrullDimension.OneDivPosCastPos
public import P.ThetaIntegralModels.KrullDimension.MaxRange
public import P.ThetaIntegralModels.KrullDimension.ArithmeticAbelianHeights3
public import P.ThetaIntegralModels.SiegelModularForms.AIdentity
public import P.ThetaIntegralModels.KrullDimension.ArithmeticAbelianHeights
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

private theorem primrecInProof : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrecFactorial : Primrec Nat.factorial := by
  have hf : Primrec₂ fun n a : ℕ => (n + 1) * a :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1)) .snd
  refine (Primrec.nat_rec₁ 1 hf).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem primrecInProof_61 : Primrec arithmeticAbelianHeights_41 :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp .id (Primrec.nat_add.comp .id (.const 1))) (.const 2)

private theorem primrecInProof_23 : Primrec arithmeticAbelianHeights_20 := by
  have h1 : Primrec fun g : ℕ => 2 * (g + 1) ^ 2 * 4 ^ g :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (primrecInProof.comp (Primrec.nat_add.comp .id (.const 1)) (.const 2))) (primrecInProof.comp (.const 4) .id)
  have h2 : Primrec fun g : ℕ => 2 + 2 * g ^ 2 * 2 ^ g :=
    Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 2) (primrecInProof.comp .id (.const 2))) (primrecInProof.comp (.const 2) .id))
  exact Primrec.nat_mul.comp h1 (Primrec.nat_add.comp (primrecInProof.comp h2 .id) (.const 1))

private theorem primrecFactorial_7 : Primrec factorialInProof_41 := by
  have hs : Primrec fun g : ℕ => arithmeticAbelianHeights_41 g + 1 := Primrec.nat_add.comp primrecInProof_61 (.const 1)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
    (primrecFactorial.comp hs)) hs) (primrecInProof.comp (.const 2) hs)

private theorem primrecFactorial_6 : Primrec₂ factorialInProof_51 := by
  have hD2Impl : Primrec fun p : ℕ × ℕ => p.2 ^ 2 := primrecInProof.comp .snd (.const 2)
  have h1 : Primrec fun p : ℕ × ℕ => 1 + 4 * p.1 * p.2 ^ 2 :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 4) .fst) hD2Impl)
  have h2 : Primrec fun p : ℕ × ℕ => 3 ^ (p.1 + 16 * p.1 * p.2 ^ 2) :=
    primrecInProof.comp (.const 3)
      (Primrec.nat_add.comp .fst (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 16) .fst) hD2Impl))
  have h3 : Primrec fun p : ℕ × ℕ => 48 * 3 ^ (p.1 + 16 * p.1 * p.2 ^ 2) * p.2 ^ 6 * factorialInProof_41 p.1 :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 48) h2)
      (primrecInProof.comp .snd (.const 6))) (primrecFactorial_7.comp .fst)
  exact Primrec.nat_add.comp h1 h3

theorem computableDual : Computable dualInProof_12 :=
  (Primrec.nat_mul.comp (.const 2) (primrecFactorial_6.comp .id primrecInProof_23)).to_comp.of_eq fun g =>
    (dualInProof_12.eq_1 g).symm

theorem valuePosFactorial {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hle : dualInProof_12 g ≤ M) :
    FactorialConditionCondition g (1 / arithmeticAbelianHeights_20 g) M := by
  have hD : (0 : ℝ) < arithmeticAbelianHeights_20 g := by exact_mod_cast valuePos_89 g
  have hL : 2 * factorialInProof_51 g (arithmeticAbelianHeights_20 g) ≤ M := (dualInProof_12.eq_1 g).symm.trans_le hle
  refine ⟨one_div_pos.mpr hD, hM, h4, fun g' hg' => ?_, factorialCondition_8 (valuePos_89 g) (by omega),
    factorialCondition_8 (valuePos_89 g) (by omega)⟩
  refine (reflSucc g' hM h4).normLeSingle (one_div_le_one_div_of_le ?_ ?_)
  · exact_mod_cast valuePos_89 g'
  · exact_mod_cast unfoldPowLePowRightLe hg'

theorem dualInProof_72 : ∀ g : ℕ, 2 ≤ g → ∀ M : ℕ, 0 < M → dualInProof_12 g ≤ M → 4 ∣ M →
    (∃ T : ConeConeFrameData g M, T.PolynomialCyclotomicExpConeData) ∧ TrdegCardCondition g M ∧ MatrixSiegelCondition_82 g M ∧
      SubalgebraOpensLinearIndependent g M := by
  intro g hg M hM hle h4
  have hL := valuePosFactorial hM h4 hle
  have hF : ∀ g' ≤ g, ArithmeticAbelianHeightsCondition_25 g' M := fun g' hg' => aIdentity_52 (hL.mono hg')
  obtain ⟨hfin, htrImpl, -, -, logHeightLeNum⟩ := hF g le_rfl
  exact ⟨existsLeRflAIdentity SubringCarrier.submoduleQuotient_2 SubringCarrier.arithmeticAbelianHeights_63
    SubringCarrier.arithmeticAbelianHeights_85 SubringCarrier.hflatIdeal hg hL hF, htrImpl, framePolynomial hfin, logHeightLeNum⟩

end Arithmetic.AbelianHeights
