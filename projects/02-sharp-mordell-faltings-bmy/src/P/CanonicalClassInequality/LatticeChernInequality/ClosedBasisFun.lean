import P.CanonicalClassInequality.LatticeChernInequality.Count
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem closedBasisFun : ContainsSpecialLinearCondition_6 := by
  intro hO hS L Ω K _ _ _ _ _ t x ht hx B hB P logHeightInProof_11 hfP
  have := hx.closed
  obtain ⟨⟨o, -⟩, -⟩ := hO 1
  let e := Pi.basisFun K (Fin 1)
  let G : Finset (Fin 1 → K) := Finset.univ.biUnion fun i => (1 : Finset K).image (· • e i)
  have hch : MvPolynomialReflMoveIntegerCases L Ω o G e (fun _ => isAlgClosedIsLocalRing K (1 : Finset K)) :=
    univGt_9 (L := L) (Ω := Ω) o e (fun _ => 1) (fun _ => oneMemOneOneNeZero)
  have hs1 : ReadCondition L Ω (isAlgClosedIsLocalRing K (1 : Finset K)) 0 := fun V _ => by rw [oneIdentity_71, oneIdentity_51]
  have h1 : ∀ E, B (isAlgClosedIsLocalRing K (1 : Finset K)) E = 0 := fun E => by
    rw [hB.symm, ProjectiveVarietiesCondition_3.right hB hs1.natDegreeNeEval E, map_zero]
  set N := isAlgClosedIsLocalRing K (1 : Finset K) + P with hN
  have hfN : B (ringHomBound K t) N = B (ringHomBound K t) P := by
    rw [hN, map_add, hB.symm (ringHomBound K t), h1, zero_add]
  have hNN : B N N = B P P := by
    rw [hN, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h1, h1, hB.symm P, h1]; ring
  have hmono : ∀ m : ℕ, mono (fun _ : Fin 1 => N) (Finsupp.single 0 m) = (m : ℚ) • N := fun m => by
    simp [mono]
  obtain ⟨C, hC⟩ := hS L Ω K t x ht hx B hB (Fin 1 → K) (Fin 1) o G e _ hch ⟨0⟩ P
  obtain ⟨m, hm⟩ := exists_nat_gt (|C| / B (ringHomBound K t) P + 2 * |C| / B P P + 1)
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 ≤ |C| / B (ringHomBound K t) P := div_nonneg (abs_nonneg _) hfP.le
    have : 0 ≤ 2 * |C| / B P P := div_nonneg (by positivity) logHeightInProof_11.le
    linarith
  have hmAImpl : |C| < m * B (ringHomBound K t) P := by
    have : |C| / B (ringHomBound K t) P < m := by
      have : 0 ≤ 2 * |C| / B P P := div_nonneg (by positivity) logHeightInProof_11.le
      linarith
    rwa [div_lt_iff₀ hfP] at this
  have hmBImpl : 2 * |C| < m * B P P := by
    have : 2 * |C| / B P P < m := by
      have : 0 ≤ |C| / B (ringHomBound K t) P := div_nonneg (abs_nonneg _) hfP.le
      linarith
    rwa [div_lt_iff₀ logHeightInProof_11] at this
  have hlowImpl : NumberFieldAddSubmonoidCondition o m {Finsupp.single (0 : Fin 1) m} := by
    intro α hα
    rw [Finset.mem_singleton] at hα
    subst hα
    refine ⟨by simp, fun β hβ _ => ?_⟩
    rw [Finset.mem_singleton]
    refine Finsupp.ext fun i => ?_
    rw [Fin.fin_one_eq_zero i]
    simpa [Fin.sum_univ_one] using hβ
  have hmo : ∀ α ∈ ({Finsupp.single (0 : Fin 1) m} : Finset (Fin 1 →₀ ℕ)),
      mono (fun i => isAlgClosedIsLocalRing K (1 : Finset K) + P) α = (m : ℚ) • N := by
    intro α hα
    rw [Finset.mem_singleton] at hα
    subst hα
    exact hmono m
  obtain ⟨φ, hφ, hsym⟩ := hC m _ hlowImpl (fun α hα => by
      rw [hmo α hα, map_smul, Rat.smul_def, hfN]
      have := le_abs_self C
      push_cast
      nlinarith [abs_nonneg C]) (by
      rw [Finset.sum_congr rfl fun α hα => by rw [hmo α hα], Finset.sum_singleton, Finset.card_singleton]
      simp only [map_smul, LinearMap.smul_apply, Rat.smul_def, hNN]
      have := le_abs_self C
      push_cast
      nlinarith [abs_nonneg C])
  have hG : (G : Set (Fin 1 → K)) = {e 0} := by
    ext w
    simp [G]
  have hsetImpl : (natDegreeNeEval e '' (G : Set (Fin 1 → K))) ^ m = {X 0 ^ m} := by
    rw [hG, Set.image_singleton, Set.singleton_pow]
    simp [natDegreeNeEval, e]
  have hspImpl := yMemSubmodule_2 (hsym ⊤ overValuationSubring_2)
  rw [hsetImpl, Submodule.mem_span_singleton] at hspImpl
  obtain ⟨a, ha⟩ := hspImpl
  have ha0 : a ≠ 0 := by rintro rfl; exact hφ (by rw [← ha, zero_smul])
  have hcoImpl : φ.coeff (Finsupp.single 0 m) = a := by
    rw [← ha, coeff_smul, X_pow_eq_monomial, coeff_monomial, if_pos rfl, smul_eq_mul, mul_one]
  have hE : EffectiveFormImpl L Ω ((m : ℚ) • P) := by
    refine valuationBound_29.mpr ⟨a, ha0, fun V hV => ?_⟩
    have h2 := specIffTop (lcoeff K (Finsupp.single (0 : Fin 1) m)) (hsym V hV)
    rw [hsetImpl, Set.image_singleton] at h2
    have h3 : lcoeff K (Finsupp.single (0 : Fin 1) m) (X 0 ^ m) = 1 := by
      rw [lcoeff_apply, X_pow_eq_monomial, coeff_monomial, if_pos rfl]
    rw [h3] at h2
    have h4 := valuationLeMul_3 (S := {1}) (γ' := 1) (fun s hs => by rw [Set.mem_singleton_iff.mp hs, map_one]) h2
    rwa [lcoeff_apply, hcoImpl, mul_one] at h4
  have hm0 : (m : ℚ) ≠ 0 := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this.ne'
  have := effectiveForm_7 (q := 1 / (m : ℚ)) (by positivity) hE
  rwa [smul_smul, one_div, inv_mul_cancel₀ hm0, one_smul] at this

end Arithmetic.Parshin.LatticeChernInequality
