module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition13

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {ι : Type} {d : ℕ}

public theorem hpresInlInr : ArithmeticAbelianHeightsCondition_217 := by
  intro hN hF ι _ P h d 𝒢 hP hpres g p hg
  obtain ⟨N, inlInr, isIntegralInProof_183⟩ := hN ι P h d 𝒢 hP hpres g hg
  choose E rEPred_3 hEx using hpres.2.2.2.2.1
  filter_upwards [hF ι d 𝒢.coord E N rEPred_3 inlInr p] with a ha
  intro x hx hgx
  exact ha x ⟨fun i => hEx i x hx.1, isIntegralInProof_183 x hx.1 hgx⟩ hx.2

private lemma continuousGtMvPolynomial_2 {Z : Type} [TopologicalSpace Z]
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) {s : Z → Fin d → ℂ} {y : Z → ℂ}
    (hs : Continuous s) (hy : Continuous y) : Continuous fun z => mvPolynomialInProof_21 F (s z) (y z) := by
  have : (fun z => mvPolynomialInProof_21 F (s z) (y z)) = fun z =>
      ∑ k ∈ Finset.range (F.natDegree + 1), eval (s z) (F.coeff k) * y z ^ k := by
    funext z
    rw [mvPolynomialInProof_21, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [this]
  exact continuous_finsetSum _ fun k _ =>
    ((MvPolynomial.continuous_eval _).comp hs).mul (hy.pow k)

private lemma isClosedCoord (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) :
    IsClosed (mvPolynomialEval_21 coord E N) := by
  have hs : Continuous fun x : ι → ℂ => fun j => eval x (coord j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have : mvPolynomialEval_21 coord E N =
      (⋂ i, {x | mvPolynomialInProof_21 (E i) (fun j => eval x (coord j)) (x i) = 0}) ∩
        {x | eval (fun j => eval x (coord j)) N = 0} := by
    ext x
    simp [mvPolynomialEval_21]
  rw [this]
  exact (isClosed_iInter fun i =>
    isClosed_eq (continuousGtMvPolynomial_2 (E i) hs (continuous_apply i)) continuous_const).inter
    (isClosed_eq ((MvPolynomial.continuous_eval N).comp hs) continuous_const)

public theorem coordInProof_7 :
    ArithmeticAbelianHeightsCondition_406 := by
  intro hA hB ι _ d coord E N hE hN p
  exact hA ι d _ p (isClosedCoord coord E N)
    fun i₀ b => hB ι d coord E N hE hN p i₀ b

end Arithmetic.AbelianHeights
