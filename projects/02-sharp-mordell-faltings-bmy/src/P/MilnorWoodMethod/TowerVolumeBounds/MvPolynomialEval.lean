import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

namespace Arithmetic.MilnorWood.Core

section
variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma addGt_15 {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f g : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) (hg : U.OpensDifferentiableAtToMulData g) :
    U.OpensDifferentiableAtToMulData fun z => f z + g z :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private lemma hfMulApply {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f g : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) (hg : U.OpensDifferentiableAtToMulData g) :
    U.OpensDifferentiableAtToMulData fun z => f z * g z :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma differentiableOnConstGt_3 (U : SpaceMvPolynomialIsCoveringMapOnData X n) : U.OpensDifferentiableAtToMulData fun _ => (0 : ℂ) :=
  fun _ _ _ => differentiableOn_const 0

private def idealMvPolynomial_69 (U : SpaceMvPolynomialIsCoveringMapOnData X n) {r : ℕ} (g : Fin r → X → ℂ)
    (hP : ∀ c : MvPolynomial (Fin n) ℂ, U.OpensDifferentiableAtToMulData fun z => MvPolynomial.eval (U.p z) c) :
    Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {Q | ∃ a : Fin r → X → ℂ, (∀ i, U.OpensDifferentiableAtToMulData (a i)) ∧
    ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) Q = ∑ i, a i z * g i z}
  add_mem' := by
    rintro Q₁ Q₂ ⟨a, ha, hQa⟩ ⟨b, hb, hQb⟩
    refine ⟨fun i z => a i z + b i z, fun i => addGt_15 (ha i) (hb i), fun z hz => ?_⟩
    simp only [map_add, hQa z hz, hQb z hz, add_mul, Finset.sum_add_distrib]
  zero_mem' := ⟨fun _ _ => 0, fun _ => differentiableOnConstGt_3 U, fun z _ => by simp⟩
  smul_mem' := by
    rintro c Q ⟨a, ha, hQa⟩
    refine ⟨fun i z => MvPolynomial.eval (U.p z) c * a i z, fun i => hfMulApply (hP c) (ha i), fun z hz => ?_⟩
    simp only [smul_eq_mul, map_mul, hQa z hz, Finset.mul_sum, mul_assoc]

private lemma cGt_2 (hM : TopologicalSpaceMvPolynomial) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) (c : ℂ) :
    U.MvPolynomialEvalCondition_3 fun _ => c :=
  (hM n X U hU).2.2.1 _ _ ((hM n X U hU).1 (MvPolynomial.C c)) fun x _ => by simp

private lemma addGt_28 (hM : TopologicalSpaceMvPolynomial) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {f g : X → ℂ}
    (hf : U.MvPolynomialEvalCondition_3 f) (hg : U.MvPolynomialEvalCondition_3 g) : U.MvPolynomialEvalCondition_3 fun z => f z + g z :=
  ((hM n X U hU).2.1 f g hf hg).1

private lemma mulGt_5 (hM : TopologicalSpaceMvPolynomial) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {f g : X → ℂ}
    (hf : U.MvPolynomialEvalCondition_3 f) (hg : U.MvPolynomialEvalCondition_3 g) : U.MvPolynomialEvalCondition_3 fun z => f z * g z :=
  ((hM n X U hU).2.1 f g hf hg).2

private lemma powGt_4 (hM : TopologicalSpaceMvPolynomial) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {f : X → ℂ}
    (hf : U.MvPolynomialEvalCondition_3 f) (k : ℕ) : U.MvPolynomialEvalCondition_3 fun z => f z ^ k := by
  induction k with
  | zero => simpa using cGt_2 hM hU 1
  | succ k ih => simpa only [pow_succ] using mulGt_5 hM hU ih hf

private lemma evalGt_53 (hM : TopologicalSpaceMvPolynomial) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {s : X → ℂ}
    (hs : U.MvPolynomialEvalCondition_3 s) (R : Polynomial (MvPolynomial (Fin n) ℂ)) :
    U.MvPolynomialEvalCondition_3 fun z => R.eval₂ (MvPolynomial.eval (U.p z)) (s z) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval₂_add] using addGt_28 hM hU hp hq
  | monomial k a =>
    simpa only [Polynomial.eval₂_monomial] using
      mulGt_5 hM hU ((hM n X U hU).1 a) (powGt_4 hM hU hs k)

private lemma sumGt_8 (hM : TopologicalSpaceMvPolynomial) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {r : ℕ}
    (f : Fin r → X → ℂ) (hf : ∀ i, U.MvPolynomialEvalCondition_3 (f i)) : U.MvPolynomialEvalCondition_3 fun z => ∑ i, f i z := by
  have h := Finset.sum_induction (fun i => f i) U.MvPolynomialEvalCondition_3 (fun a b ha hb => addGt_28 hM hU ha hb)
    ((hM n X U hU).2.2.1 _ _ (cGt_2 hM hU 0) fun x _ => rfl) (s := Finset.univ) fun i _ => hf i
  exact (hM n X U hU).2.2.1 _ _ h fun x _ => by simp

end

private lemma sumNeZero_6 {X : Type} {r : ℕ} (g : Fin r → X → ℂ) (F : Set X) (hF : F.Finite)
    (h : ∀ x ∈ F, ∃ i, g i x ≠ 0) : ∃ c : Fin r → ℂ, ∀ x ∈ F, ∑ i, c i * g i x ≠ 0 := by
  let q : X → Polynomial ℂ := fun x => ∑ i : Fin r, Polynomial.C (g i x) * Polynomial.X ^ (i : ℕ)
  have hq : ∀ x ∈ F, q x ≠ 0 := by
    intro x hx h0
    obtain ⟨i, hi⟩ := h x hx
    have := congrArg (fun p => Polynomial.coeff p i) h0
    simp [q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj] at this
    exact hi this
  obtain ⟨t, ht⟩ := (hF.biUnion fun x hx => Polynomial.finite_setOfPred_isRoot (hq x hx)).exists_notMem
  refine ⟨fun i => t ^ (i : ℕ), fun x hx h0 => ht (Set.mem_biUnion hx ?_)⟩
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← h0]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem mvPolynomialEval_33 : ModelConditionCondition_46 := by
  intro hL n r X _ U g hU hg
  have hM : TopologicalSpaceMvPolynomial := hL.detIdentityZeroLeOne
  have hP : ∀ c : MvPolynomial (Fin n) ℂ, U.OpensDifferentiableAtToMulData fun z => MvPolynomial.eval (U.p z) c :=
    fun c => ((hM n X U hU).1 c).1
  refine ⟨idealMvPolynomial_69 U g hP, ?_, fun Q hQ => hQ⟩
  ext ξ
  constructor
  · rintro ⟨z, ⟨hz, hgzImpl⟩, rfl⟩
    refine ⟨hU.2.1 z hz, ?_⟩
    rintro Q ⟨a, -, hQa⟩
    rw [hQa z hz]
    simp [hgzImpl]
  · rintro ⟨hΔ, hI⟩
    by_contra hNeInProof
    have hSLeUniv : ∀ x ∈ U.detLogIff ξ, ∃ i, g i x ≠ 0 := by
      intro x hx
      by_contra h
      push Not at h
      exact hNeInProof ⟨x, ⟨hx.1, h⟩, hx.2⟩
    obtain ⟨c, hc⟩ := sumNeZero_6 g (U.detLogIff ξ) (hU.2.2.2 ξ) hSLeUniv
    set h : X → ℂ := fun x => ∑ i, c i * g i x with h_def
    have hh : U.MvPolynomialEvalCondition_3 h :=
      sumGt_8 hM hU _ fun i => mulGt_5 hM hU (cGt_2 hM hU (c i)) (hg i)
    obtain ⟨a, P, hPa⟩ := (hM n X U hU).2.2.2.1 h hh
    set s : X → ℂ := fun z => MvPolynomial.eval (U.p z) U.Δ ^ a * h z with hSEqPow
    have hs : U.MvPolynomialEvalCondition_3 s := mulGt_5 hM hU (powGt_4 hM hU ((hM n X U hU).1 U.Δ) a) hh
    set D : X → ℂ := fun z => P.divX.eval₂ (MvPolynomial.eval (U.p z)) (s z) with divXEval
    have hD : U.MvPolynomialEvalCondition_3 D := evalGt_53 hM hU hs P.divX
    have hmem : P.coeff 0 ∈ idealMvPolynomial_69 U g hP := by
      refine ⟨fun i z => -(c i * (MvPolynomial.eval (U.p z) U.Δ ^ a * D z)), fun i => ?_, fun z hz => ?_⟩
      · have := mulGt_5 hM hU (cGt_2 hM hU (-c i))
          (mulGt_5 hM hU (powGt_4 hM hU ((hM n X U hU).1 U.Δ) a) hD)
        exact fun O σ hσ => (this.1 O σ hσ).congr fun ξ _ => by simp
      · have hzeroImpl : P.eval₂ (MvPolynomial.eval (U.p z)) (s z) = 0 := by
          rw [hPa (U.p z) (hU.2.1 z hz), finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 (U.p z))]
          exact Finset.prod_eq_zero (i := z) ((Set.Finite.mem_toFinset _).2 ⟨hz, rfl⟩) (by simp [s])
        have hsplit := congrArg (fun R => R.eval₂ (MvPolynomial.eval (U.p z)) (s z)) (Polynomial.X_mul_divX_add P)
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at hsplit
        rw [hzeroImpl] at hsplit
        have hcoeff : MvPolynomial.eval (U.p z) (P.coeff 0) = -(s z * D z) := by
          rw [divXEval]; linear_combination hsplit
        rw [hcoeff, hSEqPow, h_def]
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    refine absurd (hI _ hmem) ?_
    rw [← Polynomial.eval₂_at_zero, hPa ξ hΔ, finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 ξ)]
    refine Finset.prod_ne_zero_iff.2 fun x hx => ?_
    rw [Set.Finite.mem_toFinset] at hx
    simpa [hΔ] using hc x hx

end Arithmetic.MilnorWood.Core
