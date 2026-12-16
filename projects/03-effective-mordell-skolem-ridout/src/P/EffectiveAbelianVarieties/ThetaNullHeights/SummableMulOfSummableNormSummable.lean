import P.EffectiveAbelianVarieties.ThetaNullHeights.LiftConditionLiftCondition
import P.ThetaIntegralModels.ThetaConstants.ProdGt

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

open MvPolynomial

namespace MatrixSiegelCondition_96

variable {g M : ℕ}

def evalCexp_3 (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M)
    (P : MvPolynomial (Fin g) ℂ) (n : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  eval (fun j => ((n.1 j + ((c.1.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) + Complex.I * ((n.2 j + ((c.2.1 j : ℕ) : ℝ) / M : ℝ) : ℂ))
      P *
    cexpInProof τ (fun j => ((c.1.2 j : ℕ) : ℂ) / M) (fun j => n.1 j + ((c.1.1 j : ℕ) : ℝ) / M) *
    cexpInProof τ (fun j => ((c.2.2 j : ℕ) : ℂ) / M) (fun j => n.2 j + ((c.2.1 j : ℕ) : ℝ) / M)

theorem evalCexpIdentity_2 (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M)
    (P : MvPolynomial (Fin g) ℂ) : evalCexp τ c P = ∑' n, evalCexp_3 τ c P n := rfl

def cexpInProof_20 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (e : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) : ℂ :=
  prodInProof s (fun j => n j + ((e.1 j : ℕ) : ℝ) / M) *
    cexpInProof τ (fun j => ((e.2 j : ℕ) : ℂ) / M) (fun j => n j + ((e.1 j : ℕ) : ℝ) / M)

theorem prodIdentity_88 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (e : CharZeroDerivationRankGermData g M) :
    prodCexp s M τ 0 e = ∑' n, cexpInProof_20 s τ e n := by
  unfold prodCexp prodCexp_2 cexpInProof_20
  simp only [Pi.zero_apply, zero_add]

theorem summableGtCexp (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (e : CharZeroDerivationRankGermData g M) : Summable fun n => ‖cexpInProof_20 s τ e n‖ :=
  prodGt_4 s hτ _ _

theorem evalCexpEqPowerset {ι : Type} [DecidableEq ι] (s : Finset ι) (l : ι → Fin g)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) (n : (Fin g → ℤ) × (Fin g → ℤ)) :
    evalCexp_3 τ c (∏ i ∈ s, X (l i)) n = ∑ t ∈ s.powerset, Complex.I ^ (s \ t).card *
      (cexpInProof_20 (t.val.map l) τ c.1 n.1 * cexpInProof_20 ((s \ t).val.map l) τ c.2 n.2) := by
  simp only [evalCexp_3, cexpInProof_20, map_prod, eval_X]
  rw [Finset.prod_add, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [prodInProof, Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod]
  ring

theorem summableMembership {ι : Type} [DecidableEq ι] (s : Finset ι) (l : ι → Fin g)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (c : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) :
    Summable (evalCexp_3 τ c (∏ i ∈ s, X (l i))) := by
  rw [funext (evalCexpEqPowerset s l τ c)]
  exact summable_sum fun t _ => (summable_mul_of_summable_norm (summableGtCexp _ hτ _)
    (summableGtCexp _ hτ _)).mul_left _

theorem evalCexpIdentity_3 (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M)
    (P Q : MvPolynomial (Fin g) ℂ) : evalCexp_3 τ c (P + Q) = evalCexp_3 τ c P + evalCexp_3 τ c Q := by
  funext n
  simp only [evalCexp_3, map_add, Pi.add_apply]
  ring

theorem evalCexpIdentity_7 (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M)
    (a : ℂ) (P : MvPolynomial (Fin g) ℂ) : evalCexp_3 τ c (C a * P) = fun n => a * evalCexp_3 τ c P n := by
  funext n
  simp only [evalCexp_3, map_mul, eval_C]
  ring

theorem monomialEqUniv_2 (m : Fin g →₀ ℕ) (a : ℂ) :
    monomial m a = C a * ∏ i ∈ Finset.univ.sigma fun j => Finset.range (m j), X (R := ℂ) i.1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_sigma]
  simp only [Finset.prod_const, Finset.card_range]

theorem summableEvalCexp {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (c : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) (P : MvPolynomial (Fin g) ℂ) :
    Summable (evalCexp_3 τ c P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [monomialEqUniv_2, evalCexpIdentity_7]
    exact (summableMembership _ _ hτ c).mul_left a
  | add P Q hP hQ =>
    rw [evalCexpIdentity_3]
    exact hP.add hQ

end MatrixSiegelCondition_96

open MatrixSiegelCondition_96 in
theorem tsumAddSmulEqCMul : MatrixSiegelCondition_96 := by
  intro g M τ c hτ
  refine ⟨⟨fun P Q => ?_, fun a P => ?_⟩, fun ι _ s l => ?_⟩
  · rw [evalCexpIdentity_2, evalCexpIdentity_2, evalCexpIdentity_2, evalCexpIdentity_3]
    exact (summableEvalCexp hτ c P).tsum_add (summableEvalCexp hτ c Q)
  · rw [evalCexpIdentity_2, evalCexpIdentity_2, smul_eq_C_mul, evalCexpIdentity_7, smul_eq_mul]
    exact tsum_mul_left
  · rw [evalCexpIdentity_2, funext (evalCexpEqPowerset s l τ c)]
    rw [Summable.tsum_finsetSum fun t _ => (summable_mul_of_summable_norm (summableGtCexp _ hτ _)
      (summableGtCexp _ hτ _)).mul_left _]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [tsum_mul_left, prodIdentity_88, prodIdentity_88,
      tsum_mul_tsum_of_summable_norm (summableGtCexp _ hτ _) (summableGtCexp _ hτ _)]

end Arithmetic.AbelianHeights.ThetaNullHeight
