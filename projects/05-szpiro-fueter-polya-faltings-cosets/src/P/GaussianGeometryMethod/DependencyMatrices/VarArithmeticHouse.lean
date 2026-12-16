import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

private theorem sumBound_106 {α : Type} (f : α → ℕ) : ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.map_cons, List.sum_cons]
      exact (sumBound_106 f h).trans (Nat.le_add_left _ _)

private theorem sumGt_18 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (primesCondition_5 : PrimesCondition) (hAnd : PrimesCondition_2)
    (univInvFun : PrimesLogCondition_6) {α : Type} (sz : α → ℕ) (c : ℝ) (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.EvalGtNcardCondition (sz x * c) (r x)) → S.EvalGtNcardCondition ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P
  | [], _ => primesCondition_5 S 0 _ (fun _ => True) _ (univInvFun S _ fun _ _ => trivial) (by simp)
      (fun _ _ _ x hx => absurd hx (by simp))
  | x :: l, h => by
    refine primesCondition_5 S _ _ _ _ (hAnd S _ _ _ _ (h x (List.mem_cons.2 (Or.inl rfl)))
      (sumGt_18 S primesCondition_5 hAnd univInvFun sz c r l fun y hy => h y (List.mem_cons.2 (Or.inr hy))))
      (le_of_eq (by simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring)) ?_
    intro P _ hP y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hP.1, hP.2 y hy]

theorem varArithmeticHouse : DepConditionLiouvilleCondition := by
  intro varArithmetic depCondition_8 evalEqZero_3 liouvilleInProof_8 liouvilleInProof_7 A d n ι _ _ K dep τ a hK hS V 𝒲 M epInProof_3 hsum hM hLamBound_6
  obtain ⟨-, -, -, -, -, -, -, primesCondition_5, hAnd, -, hEx, univInvFun, -, hTypeInProof_11, -⟩ := varArithmetic.leAddRightGood
  have hμ : 0 ≤ K.μ := hK.valueNonneg_10
  have injectiveWord : ∀ x ∈ 𝒲, K.S.EvalGtNcardCondition (subalgebraMvPolynomial_2 x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, ZModCondition ((P : ℕ) ^ n) a.F E (90 * K.π) →
        RealValuedLattice.rankDistance (A.red P (x.eval V.val)) (x.eval fun i => a.specialisesElim i.y i.s i.t (i.β * K.sig) P E) ≤
          subalgebraMvPolynomial_2 x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : subalgebraMvPolynomial_2 x ≤ K.Q := (sumBound_106 subalgebraMvPolynomial_2 hx).trans hsum
    have h9Impl : 100 * K.Q ^ 1 ≤ K.Q ^ 9 := hK.powBoundInProof_13 (by norm_num)
    have heightLeFinrank : subalgebraMvPolynomial_2 x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h9Impl; omega
    have hTSubsetIcc := (liouvilleInProof_8 a hK hS).1 V.val (fun i => a.specialisesElim i.y i.s i.t (i.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3 x
      (submoduleInProof_6.ForAllDataInProof.mono (fun i hi => ((liouvilleInProof_7 a hK hS V).2 i hi).2) (epInProof_3 x hx)) heightLeFinrank
    exact primesCondition_5 K.S _ _ _ _ hTSubsetIcc.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have hallImpl := sumGt_18 K.S primesCondition_5 hAnd univInvFun subalgebraMvPolynomial_2 (4 * K.μ) _ 𝒲 injectiveWord
  have hdvd := hTypeInProof_11 K.S M (K.Q * K.J) hM hLamBound_6
  have hNeInProof : K.S.EvalGtNcardCondition 1 fun P => P ≠ a.q :=
    ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have hfam := (evalEqZero_3 K hK a.F a.F a.wittVector_4 1 a.hElimGt (fun α => (a.size α).2) (depCondition_8 K dep τ hK hS).card.2.2).1
  obtain ⟨P, hPW, ⟨⟨hMemCons, hPowBound_76⟩, realInProof_31⟩, E, hE⟩ :=
    hEx K.S _ _ (hAnd K.S _ _ _ _ (hAnd K.S _ _ _ _ (hAnd K.S _ _ _ _ hallImpl hdvd) hNeInProof) hfam) (hK.xLtCard (by
      have h1 : ((𝒲.map subalgebraMvPolynomial_2).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by linarith)
      have h2 : (K.Q : ℝ) * K.J ≤ K.μ := by
        have := mul_le_mul_of_nonneg_right (hK.relLe (i := 1) (j := 20) (by norm_num)) hK.valuePos_3.le
        rw [pow_one] at this
        exact this.trans hK.powBoundInProof_83
      have h3 : 1 ≤ K.μ := hK.oneBound_22
      have h4 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.powLeF (by norm_num)
      rw [pow_one] at h4
      have h5 : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
        mul_le_mul_of_nonneg_right (by linarith [hK.leTransOnePosLe]) hμ
      linarith))
  refine ⟨P, hPW, realInProof_31, hPowBound_76.1, E, hE.1, fun x hx => ?_⟩
  have hd := (hMemCons x hx).2 E ⟨hE.1, hE.2.trans (by linarith [hK.arithmeticOrder.1])⟩
  have hvImpl : RealValuedLattice.val (A.red P (x.eval V.val)) = RealValuedLattice.val (x.eval V.val) := A.rank_red P _
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.powStrictBound_2 4) (hK.relLe (by norm_num))
  rw [← hvImpl]
  refine (RealValuedLattice.subBound _ _).trans (hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  linarith

end Arithmetic.E.RuleSystemTransfer
