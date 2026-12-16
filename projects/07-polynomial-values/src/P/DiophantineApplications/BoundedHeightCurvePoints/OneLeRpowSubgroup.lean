module
public import P.DiophantineApplications.BoundedHeightCurvePoints.EvalEvalLineCount

@[expose] public section

noncomputable section
namespace Corollaries.IntegralPointsOnCurves
open Polynomial Arithmetic.V.EffectiveForm

namespace MvPolynomialTotalDegreeCondition_16

theorem mvPolynomialLeB {m : ℕ} (p : Fin m → ℚ[X]) (F : MvPolynomial (Fin m) ℚ) {D : ℕ}
    (hp : ∀ i, (p i).natDegree ≤ D) : (MvPolynomial.aeval p F).natDegree ≤ F.totalDegree * D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  calc _ ≤ (∏ i ∈ d.support, p i ^ d i).natDegree := by
        rw [Polynomial.algebraMap_eq]; exact natDegree_C_mul_le _ _
    _ ≤ ∑ i ∈ d.support, (p i ^ d i).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ i ∈ d.support, d i * D :=
        Finset.sum_le_sum fun i _ => natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hp i))
    _ = (d.sum fun _ e => e) * D := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ F.totalDegree * D := Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hd)

theorem mvPolynomialIdentity_23 {m : ℕ} (p : Fin m → ℚ[X]) (F : MvPolynomial (Fin m) ℚ) (r : ℚ) :
    (MvPolynomial.aeval p F).eval r = MvPolynomial.aeval (fun i => (p i).eval r) F := by
  rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem aevalIdentity_27 {m : ℕ} (p : Fin m → ℚ[X]) (F : MvPolynomial (Fin m) ℚ) (q : ℚ[X]) :
    MvPolynomial.aeval (fun i => (p i).comp q) F = (MvPolynomial.aeval p F).comp q := by
  rw [comp_eq_aeval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp only [comp_eq_aeval]

theorem cardLeAdd_23 {m n D : ℕ} {I : Set (MvPolynomial (Fin m) ℚ)} {T : Finset (Fin m → ℤ)}
    (p : Fin m → ℚ[X]) (hI : ∀ F ∈ I, F.totalDegree ≤ n) (hp : ∀ i, (p i).natDegree ≤ D)
    (hT : ∀ x ∈ T, (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧ ¬ NatDegreeEvalCondition I x)
    (hs : ∀ x ∈ T, ∃ s : ℤ, ∀ i, (p i).eval (s : ℚ) = x i) : T.card ≤ n * D + 1 := by
  classical
  refine not_lt.1 fun hlt => ?_
  choose! s hs using hs
  have inj : Function.Injective fun x : T => (s x : ℚ) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    refine Subtype.ext (funext fun i => ?_)
    have e : ((x i : ℤ) : ℚ) = y i := by
      rw [← hs x hx i, ← hs y hy i]
      exact congrArg (p i).eval hxy
    exact_mod_cast e
  have zero : ∀ F ∈ I, MvPolynomial.aeval p F = 0 := fun F hF => by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj (fun x => ?_) ?_
    · rw [mvPolynomialIdentity_23]
      simp only [hs x.1 x.2]
      exact (hT x.1 x.2).1 F hF
    · rw [Fintype.card_coe]
      have := (mvPolynomialLeB p F hp).trans (Nat.mul_le_mul_right D (hI F hF))
      omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < T.card)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  have hpos : 0 < (p i).natDegree := by
    by_contra h0
    have ex := hs x hx i
    have eyImpl := hs y hy i
    rw [eq_C_of_natDegree_eq_zero (p := p i) (by omega), eval_C] at ex eyImpl
    exact hi (by exact_mod_cast ex.symm.trans eyImpl)
  refine (hT x hx).2 ⟨fun j => (p j).comp (X + C (s x : ℚ)), ⟨i, ?_⟩, fun j => ?_, fun F hF => ?_⟩
  · rw [natDegree_comp, natDegree_X_add_C, mul_one]
    exact hpos
  · simp [eval_comp, hs x hx j]
  · rw [aevalIdentity_27, zero F hF, zero_comp]

theorem expBound_4 {X : ℝ} (hX : 1 ≤ X) (n : ℕ) :
    Real.exp (max 1 (Real.log X) / (n + 1)) ≤ 3 * X ^ (1 / (n + 1) : ℝ) := by
  have differentiableOnEqExp : 0 ≤ Real.log X := Real.log_nonneg hX
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hJImpl : max 1 (Real.log X) ≤ 1 + Real.log X := max_le (by linarith) (by linarith)
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one hn]; linarith
  have h2 : max 1 (Real.log X) / (n + 1) ≤ (1 + Real.log X) / (n + 1) := div_le_div_of_nonneg_right hJImpl hn.le
  have h3 : (1 + Real.log X) / (n + 1) = 1 / (n + 1) + Real.log X * (1 / (n + 1)) := by ring
  rw [Real.rpow_def_of_pos (by linarith)]
  calc Real.exp (max 1 (Real.log X) / (n + 1)) ≤ Real.exp (1 + Real.log X * (1 / (n + 1))) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp 1 * Real.exp (Real.log X * (1 / (n + 1))) := Real.exp_add _ _
    _ ≤ 3 * Real.exp (Real.log X * (1 / (n + 1))) := by
        gcongr
        linarith [Real.exp_one_lt_d9]

theorem addLePow_10 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : 3 * G n ≤ G' n :=
  hG.le (i := 3) (hG.1.mulLeMax (i := 2) ((by norm_num : 3 ≤ 1000).trans (hG.1.powBoundInProof_7 n))
    (hG.1.up (i := 1) (by simp) (by norm_num))) (by norm_num)

theorem addBound_476 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G n * (n * G n + 1) ≤ G' n := by
  have h1 : G n ≤ G^[1] n := by simp
  have h2 : n * G n ≤ G^[2] n := hG.1.mulLeMax (hG.1.bLePow 1 n) h1
  have h3 : n * G n + 1 ≤ G^[3] n :=
    hG.1.add_memInProof h2 ((by norm_num : 1 ≤ 1000).trans (hG.1.powBoundInProof_7 n))
  exact hG.le (hG.1.mulLeMax (hG.1.up h1 (by norm_num)) h3) (by norm_num)

end MvPolynomialTotalDegreeCondition_16

open MvPolynomialTotalDegreeCondition_16 in
theorem oneLeRpowSubgroup (thin : MvPolynomialTotalDegreeCondition_41) (G G' : ℕ → ℕ) (hG : Arithmetic.V.EffectiveForm.Lift G G') (space : MvPolynomialSizedCondition G) :
    MvPolynomialTotalDegreeCondition_16 G' := by
  intro n m hm X hX I T hI hdim hT
  have hpowImpl : 1 ≤ X ^ (1 / (n + 1) : ℝ) := Real.one_le_rpow hX (by positivity)
  have hG3 : (3 * G n : ℝ) ≤ G' n := by exact_mod_cast addLePow_10 hG n
  have subgroupInProof_13 : ((G n * (n * G n + 1) : ℕ) : ℝ) ≤ G' n := by exact_mod_cast addBound_476 hG n
  have hG0Impl : (0 : ℝ) ≤ G n := by positivity
  have key : ∀ k : ℕ, (k : ℝ) ≤ G' n → (k : ℝ) ≤ G' n * X ^ (1 / (n + 1) : ℝ) := fun k hk =>
    hk.trans (le_mul_of_one_le_right (by positivity) hpowImpl)
  rcases m with _ | m
  · have hle : T.card ≤ 1 := Finset.card_le_one.2 fun x _ y _ => funext fun i => i.elim0
    have h1 : (T.card : ℝ) ≤ 1 := by exact_mod_cast hle
    have h2 : (2 : ℝ) ≤ G n := by exact_mod_cast (hG.1.addBound_4 n).trans' (by omega)
    exact key _ (by linarith)
  obtain ⟨I', h, hh, hAevalIdentity_14, consValFinOne, hzeroImpl⟩ := thin n (m + 1) I hI hdim
  have hLogLeAbcStatement : X ≤ Real.exp (max 1 (Real.log X)) :=
    (Real.exp_log (by linarith)).symm.le.trans (Real.exp_le_exp.2 (le_max_right _ _))
  rcases space n m (max 1 (Real.log X)) h I' T (by omega) (le_max_left _ _) hh hAevalIdentity_14 consValFinOne
      (fun x hx => ⟨fun i => ((hT x hx).1 i).trans hLogLeAbcStatement, hzeroImpl x (hT x hx).2.1⟩) with
    valuationCondition_94 | ⟨p, T', hsub, hcard, hdegImpl, hparImpl⟩
  · calc (T.card : ℝ) ≤ G n * Real.exp (max 1 (Real.log X) / (n + 1)) := valuationCondition_94
      _ ≤ G n * (3 * X ^ (1 / (n + 1) : ℝ)) := mul_le_mul_of_nonneg_left (expBound_4 hX n) hG0Impl
      _ = 3 * G n * X ^ (1 / (n + 1) : ℝ) := by ring
      _ ≤ G' n * X ^ (1 / (n + 1) : ℝ) := mul_le_mul_of_nonneg_right hG3 (by positivity)
  · have hT' : T'.card ≤ n * G n + 1 := cardLeAdd_23 p hI hdegImpl
      (fun x hx => (hT x (hsub hx)).2) fun x hx => (hparImpl x hx).imp fun _ hs => hs.2
    exact key _ (le_trans (by exact_mod_cast hcard.trans (Nat.mul_le_mul_left _ hT')) subgroupInProof_13)

end Corollaries.IntegralPointsOnCurves
