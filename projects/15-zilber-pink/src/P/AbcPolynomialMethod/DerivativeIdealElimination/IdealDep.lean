module
public import P.AbcPolynomialMethod.ArtinHasseExponentials.Submodule
import P.AbcPolynomialMethod.ArtinHasseExponentials.Conj

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

variable (p) in
def idealDep (c : ℝ) (Q : idealMvPowerSeries K dep) : Ideal (idealMvPowerSeries K dep) :=
  Ideal.span {x | ∃ I : ProjectiveVarietiesCondition dep, asIdealEqP p 1 I ≤ c ∧ x = D p K I Q}

theorem depDistinct [CharP K p] [Infinite K] {y : elimInr dep} (hy : y.1.2 + 1 = dep y.1.1)
    (hy0 : y.1.2 ≠ 0)
    {Q : idealMvPowerSeries K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleDep_2 p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ submoduleDep_2 p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ idealDep p 1 Q ∧
      Q₁ ∈ supported K {u : elimInr dep | u ≠ y} := by
  open VarPderivCTheory in
  obtain ⟨x, hx, hxp⟩ := sIdentity_4 (p := p) (K := K) hy hy0
  have hdx : asIdealEqP p 1 (Finsupp.single x 1) = natDegreeBound p x := by simp [finsuppEqMul]
  let T := conj K y (D p K (Finsupp.single x 1))
  have hT : ConstVarSaturationData T := conjFinsupp hy x
  have hPowEqPolynomial (g : Polynomial (subalgebraMvPolynomial K y)) : T^[p] g = Polynomial.derivative g := by
    rw [← fIdentity_8 g, conjEqPow, hxp, pderivEqPolynomial_4]
  have hitImpl (i : ℕ) : T^[i] (θ K y Q) = θ K y ((D p K (Finsupp.single x 1) ^ i) Q) :=
    conjEqPow _ i Q
  have rEqZero : θ K y Q ≠ 0 := fun h => hQ (by simpa [h] using (qIdentity_3 (y := y) Q).symm)
  have hdegImpl : ((θ K y Q).natDegree : ℝ) ≤ γ := by
    obtain ⟨a, ha⟩ := support_nonempty.2 fun h =>
      rEqZero (Polynomial.leadingCoeff_eq_zero.1 (ZeroMemClass.coe_eq_zero.1 h))
    have h1 := depIffSupport_2.1 (coeffMemSubmoduleDep_3 hγ (θ K y Q).natDegree) a ha
    have h2 := degreeNonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
    simp only [h1, Pi.one_apply, oneIdentity_80 hy, one_mul, mul_one] at h2
    linarith
  have hlt : (θ K y Q).natDegree < p := by exact_mod_cast hdegImpl.trans_lt hp
  haveI : CharP (subalgebraMvPolynomial K y) p := charP_of_injective_algebraMap' K p
  refine ⟨((Matrix.of fun i k : Fin ((θ K y Q).natDegree + 1) => (T^[i] (θ K y Q)).coeff k).det :
    idealMvPowerSeries K dep), ∑ i : Fin ((θ K y Q).natDegree + 1), (γ - i * natDegreeBound p x - i), fun h =>
    hT.matrixNeZero_4 hPowEqPolynomial rEqZero hlt (ZeroMemClass.coe_eq_zero.1 h), ?_, ?_, ?_, Subtype.property _⟩
  · rw [← Subalgebra.coe_val, AlgHom.map_det]
    refine detMemSubmoduleDep (c := fun k => (k : ℝ)) fun i k => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Subalgebra.coe_val, hitImpl]
    convert coeffMemSubmoduleDep_3 (y := y) (powMemSubmoduleDep_4 hγ (Finsupp.single x 1) i) k using 2
    simp [hdx, oneIdentity_80 hy]
  · have hValueNonneg_24 : 0 ≤ γ := (Nat.cast_nonneg _).trans hdegImpl
    refine (Finset.sum_le_card_nsmul _ _ γ fun i _ => ?_).trans ?_
    · nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ), (valuePos_16 (p := p) x).le]
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) hValueNonneg_24
  · obtain ⟨g, hg⟩ := matrixEqSum_11 fun i : Fin ((θ K y Q).natDegree + 1) =>
      hT.natDegreeBound_6 (θ K y Q) i
    have he := congrArg (ε K y) hg
    rw [polynomialEqA, map_sum] at he
    rw [he]
    refine Ideal.sum_mem _ fun i _ => ?_
    simp only [map_smul, hitImpl, qIdentity_3]
    refine Ideal.mul_mem_left _ _ (powMemIdeal_4 _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := by exact_mod_cast (Nat.lt_succ_iff.1 i.2).trans hlt.le
    rw [hdx]
    nlinarith [(valuePos_16 (p := p) x).le]

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
