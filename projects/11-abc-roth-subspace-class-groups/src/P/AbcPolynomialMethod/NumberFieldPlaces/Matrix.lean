import P.AbcPolynomialMethod.NumberFieldPlaces.ExplicitBoundsExpConditionCondition

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory
namespace ExplicitBoundsExpConditionCondition
open _root_.NumberField Matrix Function

theorem padicNormIdentity_2 (q : Nat.Primes) (x : ℚ) : PadicNormAbsoluteValueTheory.elimPadicNorm (some q) x =
    ((padicNorm (q : ℕ) x : ℚ) : ℝ) := rfl

theorem mulIdentity_181 (bGt : PadicNormAbsoluteValueTheory.ZModPointsCondition.NumberFieldPlaceCondition) (w : Option Nat.Primes) (x y : ℚ) :
    PadicNormAbsoluteValueTheory.elimPadicNorm w (x * y) = PadicNormAbsoluteValueTheory.elimPadicNorm w x * PadicNormAbsoluteValueTheory.elimPadicNorm w y := by
  rw [← bGt.1, ← bGt.1, ← bGt.1, map_mul]

theorem valuePos_44 (bGt : PadicNormAbsoluteValueTheory.ZModPointsCondition.NumberFieldPlaceCondition) (w : Option Nat.Primes) {x : ℚ} (hx : x ≠
    0) :
    0 < PadicNormAbsoluteValueTheory.elimPadicNorm w x := by
  rw [← bGt.1]
  exact AbsoluteValue.pos _ hx

theorem supportGtLog_3 (bGt : PadicNormAbsoluteValueTheory.ZModPointsCondition.NumberFieldPlaceCondition) {x : ℚ} (hx : x ≠ 0) :
    (support fun q : Nat.Primes => Real.log (PadicNormAbsoluteValueTheory.elimPadicNorm (some q) x)).Finite :=
  (bGt.2.2 x hx).1.preimage (Option.some_injective _).injOn

theorem supportGtLog_12 (bGt : PadicNormAbsoluteValueTheory.ZModPointsCondition.NumberFieldPlaceCondition) {B : Type} [Finite B] (h : B
    → ℚ)
    (J : Nat.Primes → B) : (support fun q : Nat.Primes => Real.log
        (PadicNormAbsoluteValueTheory.elimPadicNorm (some q) (h (J q)))).Finite := by
  have hβ : ∀ β : B, (support
      fun q : Nat.Primes => Real.log (PadicNormAbsoluteValueTheory.elimPadicNorm (some q) (h β))).Finite := by
    intro β
    by_cases h0 : h β = 0
    · convert Set.finite_empty
      ext q
      simp [h0, padicNormIdentity_2]
    · exact supportGtLog_3 bGt h0
  refine (Set.finite_iUnion hβ).subset fun q hq => Set.mem_iUnion.2 ⟨J q, hq⟩

theorem primesEqLog_5 (bGt : PadicNormAbsoluteValueTheory.ZModPointsCondition.NumberFieldPlaceCondition) {x : ℚ} (hx : x ≠ 0) :
    ∑ᶠ q : Nat.Primes, Real.log (PadicNormAbsoluteValueTheory.elimPadicNorm (some q) x) = -Real.log |(x : ℝ)| := by
  have h := (bGt.2.2 x hx).2.1
  rw [finsum_option (f :=
      fun w => Real.log (PadicNormAbsoluteValueTheory.elimPadicNorm w x)) (supportGtLog_3 bGt hx)] at h
  have h0 : PadicNormAbsoluteValueTheory.elimPadicNorm none x = |(x : ℝ)| := rfl
  rw [h0] at h
  linarith

open Classical in
def logInProof_148 {B τ : Type} (j : B → ℚ) (u : B → τ → ℚ) (J : Nat.Primes → B) (q : Nat.Primes) : ℝ :=
  Real.log (PadicNormAbsoluteValueTheory.elimPadicNorm (some q) (j (J q))) - if ∃ k, PadicNormAbsoluteValueTheory.elimPadicNorm (some q) (u (J q) k)
      ≠ 1 then Real.log
      (q : ℕ) else 0

theorem infinitePlaceIdentity_17 {B τ : Type} (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ,
        w x = PadicNormAbsoluteValueTheory.elimPadicNorm (some (e w)) x)
    (j : B → ℚ) (u : B → τ → ℚ) (I : B) (J : Nat.Primes → B) :
    Arithmetic.V.infinitePlaceMult j u (fun _ => I) (fun w => J (e w)) = Real.log |(j I : ℝ)| + ∑ᶠ q,
        logInProof_148 j u J q := by
  classical
  unfold Arithmetic.V.infinitePlaceMult logInProof_148
  congr 1
  · simp [Rat.infinitePlace_apply]
  · rw [← finsum_comp_equiv e]
    refine finsum_congr fun w => ?_
    simp only [(he w).1, (he w).2]

open Classical in
def heightOneSpectrum_23 (M : ℕ) (x : ℚ) : Finset ℕ :=
  (Finset.range (x.num.natAbs * x.den + 1)).filter fun q => q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1

def explicitBoundsCountingFieldsBounds_6 (M : ℕ) (x : ℚ) : ℕ := ∏ q ∈ heightOneSpectrum_23 M x, q

theorem primeNeOne {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ heightOneSpectrum_23 M x) :
    q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1 := (Finset.mem_filter.1 h).2

theorem vMembership_23 {M : ℕ} {x : ℚ} (hx : x ≠ 0) {q : ℕ} (hq : q.Prime) (hM : ¬ q ∣ M)
    (hn : padicNorm q x ≠ 1) : q ∈ heightOneSpectrum_23 M x := by
  have := Fact.mk hq
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2
      (Nat.lt_succ_of_le (Nat.le_of_dvd ?_ ?_)), hq, hM, hn⟩
  · exact Nat.mul_pos (Int.natAbs_pos.2 (Rat.num_ne_zero.2 hx)) x.den_pos
  · by_contra hd
    apply hn
    rw [hq.dvd_mul, not_or] at hd
    have h1 : padicNorm q (x.num : ℚ) = 1 :=
        (padicNorm.int_eq_one_iff _).2 (fun h => hd.1 (Int.natCast_dvd.1 h))
    have h2 : padicNorm q (x.den : ℚ) = 1 := (padicNorm.nat_eq_one_iff _).2 hd.2
    rw [← Rat.num_div_den x, padicNorm.div, h1, h2, div_one]

theorem valuePos_248 (M : ℕ) (x : ℚ) : 0 < explicitBoundsCountingFieldsBounds_6 M x :=
  Finset.prod_pos fun _ hq => (primeNeOne hq).1.pos

theorem xMembership_21 {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (h : q ∣ explicitBoundsCountingFieldsBounds_6 M x) :
    q ∈ heightOneSpectrum_23 M x := by
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (primeNeOne hp).1).1 hqp]

theorem padicNormIdentity_10 {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ heightOneSpectrum_23 M x) :
    padicNorm q (explicitBoundsCountingFieldsBounds_6 M x : ℚ) = (q : ℚ)⁻¹ := by
  have hq := (primeNeOne h).1
  have := Fact.mk hq
  have hnd : ¬ q ∣ ∏ p ∈ (heightOneSpectrum_23 M x).erase q, p := by
    intro hd
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hd
    exact Finset.ne_of_mem_erase hp ((Nat.prime_dvd_prime_iff_eq hq
      (primeNeOne (Finset.mem_of_mem_erase hp)).1).1 hqp).symm
  rw [explicitBoundsCountingFieldsBounds_6, ← Finset.mul_prod_erase _ _ h, Nat.cast_mul, padicNorm.mul,
      padicNorm.padicNorm_p_of_prime,
    (padicNorm.nat_eq_one_iff _).2 hnd, mul_one]

theorem padicNormIdentity_7 {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (t : ℤ) :
    padicNorm q ((t : ℚ) / explicitBoundsCountingFieldsBounds_6 M x) ≤ if q ∣ M ∨ padicNorm q x = 1 then 1
        else (q : ℚ) := by
  have := Fact.mk hq
  have ht : padicNorm q (t : ℚ) ≤ 1 := padicNorm.of_int t
  rw [padicNorm.div]
  by_cases hS : q ∈ heightOneSpectrum_23 M x
  · have h := primeNeOne hS
    rw [padicNormIdentity_10 hS, if_neg (by tauto), div_inv_eq_mul]
    calc padicNorm q (t : ℚ) * q ≤ 1 * q := by gcongr
      _ = q := one_mul _
  · have hnd : ¬ q ∣ explicitBoundsCountingFieldsBounds_6 M x := fun h => hS (xMembership_21 hq h)
    rw [(padicNorm.nat_eq_one_iff _).2 hnd, div_one]
    split_ifs
    · exact ht
    · exact ht.trans (by exact_mod_cast hq.one_lt.le)

theorem padicNormBound {q P : ℕ} (hq : q.Prime) (h : q ∣ P) : padicNorm q (P : ℚ) ≤
    (q : ℚ)⁻¹ := by
  have := Fact.mk hq
  have := (padicNorm.dvd_iff_norm_le (p := q) (n := 1) (z := (P : ℤ))).1
      (by simpa using Int.natCast_dvd_natCast.2 h)
  simpa using this

theorem existsHspanSubmodule {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (h : ∀ I, adjugateEqPerm μ I = 0) :
    ∃ v₀ : Fin s → ℚ, v₀ ≠ 0 ∧ ∀ φ, v₀ ⬝ᵥ μ φ = 0 := by
  classical
  have hspanImpl : Submodule.span ℚ (Set.range μ) ≠ ⊤ := by
    intro htop
    obtain ⟨t, htsImpl, hExistsLinearIndependentRange, hli⟩ := exists_linearIndependent ℚ (Set.range μ)
    let b : Module.Basis t ℚ (Fin s → ℚ) :=
        Module.Basis.mk hli (by rw [Subtype.range_coe, hExistsLinearIndependentRange, htop])
    let e : Fin s ≃ t := (Pi.basisFun ℚ (Fin s)).indexEquiv b
    have hmem : ∀ k, ∃ φ, μ φ = ((e k : t) : Fin s → ℚ) := fun k => htsImpl (e k).2
    choose I hI using hmem
    have linearIndependentInProof_54 : LinearIndependent ℚ (Matrix.of fun a k => μ (I k) a).col := by
      have heq : (Matrix.of fun a k => μ (I k) a).col = fun k => ((e k : t) : Fin s → ℚ) := by
        ext k a
        simp [Matrix.col, hI]
      rw [heq]
      exact hli.comp e e.injective
    have hd := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 linearIndependentInProof_54)
    exact hd.ne_zero (h I)
  obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hspanImpl)
  have key : ∀ x, (fun a => g fun j => if a = j then 1 else 0) ⬝ᵥ x = g x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ g x]
    simp [dotProduct, mul_comm]
  refine ⟨fun a => g fun j => if a = j then 1 else 0, fun h0 => hg0
      (LinearMap.ext fun x => ?_), fun φ => ?_⟩
  · rw [← key x, h0, zero_dotProduct, LinearMap.zero_apply]
  · rw [key]
    exact LinearMap.mem_ker.1 (hg (Submodule.subset_span ⟨φ, rfl⟩))


theorem vNeMul {s : ℕ} {Φ : Type} (f : Φ → ℚ)
    (μ : Φ → Fin s → ℚ) (M ρ C : ℕ)
    (inlStrictBound_2 : (Fin s → ℚ) → Fin C) (h : ∀ I, adjugateEqPerm μ I = 0) :
    ∃ v v', v ≠ v' ∧ inlStrictBound_2 v = inlStrictBound_2 v' ∧ (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧
      CharZeroIsAlgClosedCondition_38 M f μ (v - v') := by
  obtain ⟨v₀, hv₀, hPadicNorm_11⟩ := existsHspanSubmodule μ h
  obtain ⟨t, t', httImpl, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (C + 1) => inlStrictBound_2 (((t : ℕ) : ℚ) • v₀)) (by simp)
  refine ⟨((t : ℕ) : ℚ) • v₀, ((t' : ℕ) : ℚ) • v₀, fun heq => httImpl (Fin.ext ?_), hcol, fun φ => ?_,
    fun φ q _ => ?_⟩
  · exact_mod_cast smul_left_injective ℚ hv₀ heq
  · simp only [smul_dotProduct, hPadicNorm_11, smul_zero, abs_zero, and_self]
    positivity
  · simp only [sub_dotProduct, smul_dotProduct, hPadicNorm_11, smul_zero, sub_self, padicNorm.zero]
    split_ifs <;> positivity


def matrixInProof_342 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : Matrix (Fin s) (Fin s) ℚ :=
  Matrix.of fun a k => μ (I k) a

theorem matrixIdentity_507 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) :
    (matrixInProof_342 μ I).det = adjugateEqPerm μ I := rfl

theorem matrixUpdateCol {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) {I₀ : Fin s → Φ} (hm : adjugateEqPerm μ I₀ ≠ 0)
    (hmax : ∀ I, |adjugateEqPerm μ I| ≤ |adjugateEqPerm μ I₀|) (φ : Φ) (k : Fin s) :
    |((matrixInProof_342 μ I₀)⁻¹ *ᵥ μ φ) k| ≤ 1 := by
  have hc : (matrixInProof_342 μ I₀).updateCol k (μ φ) = matrixInProof_342 μ (Function.update I₀ k φ) := by
    ext a k'
    by_cases hk : k' = k
    · subst hk
      simp [matrixInProof_342]
    · simp [matrixInProof_342, Matrix.updateCol_ne hk, Function.update_of_ne hk]
  have h1 : ((matrixInProof_342 μ I₀)⁻¹ *ᵥ μ φ) k = adjugateEqPerm μ (Function.update I₀ k φ) / adjugateEqPerm μ I₀ := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
        Pi.smul_apply, smul_eq_mul,
      Matrix.cramer_apply, hc, Ring.inverse_eq_inv, matrixIdentity_507, matrixIdentity_507,
          div_eq_inv_mul]
  rw [h1, abs_div]
  exact (div_le_one (abs_pos.2 hm)).2 (hmax _)

theorem matrixEqSingle_3 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) {I₀ : Fin s → Φ}
    (hm : adjugateEqPerm μ I₀ ≠ 0) (k : Fin s) :
    (matrixInProof_342 μ I₀)⁻¹ *ᵥ μ (I₀ k) = Pi.single k 1 := by
  have h1 : μ (I₀ k) = matrixInProof_342 μ I₀ *ᵥ Pi.single k 1 := by
    rw [Matrix.mulVec_single_one]
    ext a
    simp [matrixInProof_342, Matrix.col]
  rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (matrixInProof_342 μ I₀)
    (by rw [matrixIdentity_507]; exact isUnit_iff_ne_zero.2 hm), Matrix.one_mulVec]

theorem matrixEqProd_3 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I₀ : Fin s → Φ) (r : Φ → ℚ)
    (J : Fin s → Φ) :
    adjugateEqPerm (fun φ a => r φ * ((matrixInProof_342 μ I₀)⁻¹ *ᵥ μ φ) a) J =
      (∏ k, r (J k)) * ((adjugateEqPerm μ I₀)⁻¹ * adjugateEqPerm μ J) := by
  have hJImpl : (Matrix.of fun a k => ((matrixInProof_342 μ I₀)⁻¹ *ᵥ μ (J k)) a) =
      (matrixInProof_342 μ I₀)⁻¹ * matrixInProof_342 μ J := by
    ext a k
    simp [matrixInProof_342, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h1 := Matrix.det_mul_row (fun k => r (J k))
      (Matrix.of fun a k => ((matrixInProof_342 μ I₀)⁻¹ *ᵥ μ (J k)) a)
  simp only [Matrix.of_apply] at h1
  rw [adjugateEqPerm, h1, hJImpl, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, matrixIdentity_507,
    matrixIdentity_507]


theorem logBound_664 (bGt : PadicNormAbsoluteValueTheory.ZModPointsCondition.NumberFieldPlaceCondition) {s : ℕ} {Φ : Type} (f : Φ → ℚ)
    (hf : ∀ φ, f φ ≠ 0)
    (μ ν : Φ → Fin s → ℚ) {M D : ℕ} (hM : 0 < M) (hD : 0 < D) (I₀ : Fin s → Φ) (hm : adjugateEqPerm μ I₀ ≠ 0)
    (hν : ∀ J, adjugateEqPerm ν J = (∏ k, ((explicitBoundsCountingFieldsBounds_6 M (f (J k)) : ℚ) / D)) *
        ((adjugateEqPerm μ I₀)⁻¹ * adjugateEqPerm μ J))
    (J : Nat.Primes → Fin s → Φ) (hJImpl : ∀ q, adjugateEqPerm ν (J q) ≠ 0) (padicNormInProof_3 : ∀ q, adjugateEqPerm μ (J q) ≠ 0)
        (q : Nat.Primes) :
    Real.log (PadicNormAbsoluteValueTheory.elimPadicNorm (some q) (adjugateEqPerm ν (J q))) ≤
      logInProof_148 (adjugateEqPerm μ) (fun I k => f (I k)) J q + -Real.log
          (PadicNormAbsoluteValueTheory.elimPadicNorm (some q) ((M : ℚ) * (D : ℚ) ^ s * adjugateEqPerm μ I₀)) := by
  have hq : (q : ℕ).Prime := q.2
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hClosedBallMembership : (M : ℚ) * (D : ℚ) ^ s * adjugateEqPerm μ I₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
  have hPosOfMulPosRightIdentity : 0 < M * ∏ k, explicitBoundsCountingFieldsBounds_6 M (f (J q k)) :=
    Nat.mul_pos hM (Finset.prod_pos fun k _ => valuePos_248 _ _)
  have hP0 : ((M * ∏ k, explicitBoundsCountingFieldsBounds_6 M (f (J q k)) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hPosOfMulPosRightIdentity.ne'
  have hidImpl : adjugateEqPerm ν (J q) * ((M : ℚ) * (D : ℚ) ^ s * adjugateEqPerm μ I₀) =
      ((M * ∏ k, explicitBoundsCountingFieldsBounds_6 M (f (J q k)) : ℕ) : ℚ) * adjugateEqPerm μ (J q) := by
    rw [hν, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    field_simp
  have habs := congrArg (PadicNormAbsoluteValueTheory.elimPadicNorm (some q)) hidImpl
  rw [mulIdentity_181 bGt (some q) (adjugateEqPerm ν (J q)), mulIdentity_181 bGt (some q) _ (adjugateEqPerm μ (J q))] at habs
  have ha := valuePos_44 bGt (some q) (hJImpl q)
  have hx := valuePos_44 bGt (some q) hClosedBallMembership
  have hb := valuePos_44 bGt (some q) (padicNormInProof_3 q)
  have hp := valuePos_44 bGt (some q) hP0
  have differentiableOnEqExp := congrArg Real.log habs
  rw [Real.log_mul ha.ne' hx.ne', Real.log_mul hp.ne' hb.ne'] at differentiableOnEqExp
  have hLogLeS : Real.log (PadicNormAbsoluteValueTheory.elimPadicNorm (some q) ((M * ∏ k, explicitBoundsCountingFieldsBounds_6 M (f (J q k)) : ℕ) :
      ℚ)) +
      Real.log (PadicNormAbsoluteValueTheory.elimPadicNorm (some q) (adjugateEqPerm μ (J q))) ≤ logInProof_148 (adjugateEqPerm μ)
          (fun I k => f (I k)) J q := by
    unfold logInProof_148
    split_ifs with hk
    · obtain ⟨k, hk⟩ := hk
      beta_reduce at hk
      have hdvd : (q : ℕ) ∣ M * ∏ k, explicitBoundsCountingFieldsBounds_6 M (f (J q k)) := by
        by_cases hMStrictBound : (q : ℕ) ∣ M
        · exact hMStrictBound.mul_right _
        · have hmem : (q : ℕ) ∈ heightOneSpectrum_23 M (f (J q k)) :=
            vMembership_23 (hf _) hq hMStrictBound (fun h1 => hk (by rw [padicNormIdentity_2, h1, Rat.cast_one]))
          have h1 : (q : ℕ) ∣ explicitBoundsCountingFieldsBounds_6 M (f (J q k)) :=
              Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem
          exact Dvd.dvd.mul_left
              (h1.trans (Finset.dvd_prod_of_mem (fun k => explicitBoundsCountingFieldsBounds_6 M (f (J q k)))
            (Finset.mem_univ k))) _
      have h2 := padicNormBound hq hdvd
      have h3 : Real.log (PadicNormAbsoluteValueTheory.elimPadicNorm (some q) ((M * ∏ k, explicitBoundsCountingFieldsBounds_6 M (f (J q k)) : ℕ) :
          ℚ)) ≤
          -Real.log (q : ℕ) := by
        rw [← Real.log_inv]
        refine Real.log_le_log hp ?_
        rw [padicNormIdentity_2]
        have h4 := (Rat.cast_le (K := ℝ)).2 h2
        rwa [Rat.cast_inv, Rat.cast_natCast] at h4
      linarith
    · have h3 : Real.log (PadicNormAbsoluteValueTheory.elimPadicNorm (some q)
        ((M * ∏ k, explicitBoundsCountingFieldsBounds_6 M (f (J q k)) : ℕ) : ℚ)) ≤ 0 := by
        refine Real.log_nonpos hp.le ?_
        rw [padicNormIdentity_2]
        have := Fact.mk hq
        exact ((Rat.cast_le (K := ℝ)).2 (padicNorm.of_nat _)).trans_eq Rat.cast_one
      linarith
  linarith


theorem logBound_644 (bGt : PadicNormAbsoluteValueTheory.ZModPointsCondition.NumberFieldPlaceCondition) (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ,
        w x = PadicNormAbsoluteValueTheory.elimPadicNorm (some (e w)) x)
    {s : ℕ} {Φ : Type} [Fintype Φ] (f : Φ → ℚ) (hf : ∀ φ, f φ ≠ 0) (μ ν : Φ → Fin s → ℚ)
        {M D : ℕ} (hM : 0 < M)
    (hD : 0 < D) (I₀ : Fin s → Φ) (hm : adjugateEqPerm μ I₀ ≠ 0)
    (hν : ∀ J, adjugateEqPerm ν J = (∏ k, ((explicitBoundsCountingFieldsBounds_6 M (f (J k)) : ℚ) / D)) *
        ((adjugateEqPerm μ I₀)⁻¹ * adjugateEqPerm μ J))
    {V : ℝ} (hV : InfinitePlaceFinitePlaceCondition_2 f μ V) (J : Nat.Primes → Fin s → Φ) (hJImpl : ∀ q, adjugateEqPerm ν (J q) ≠ 0) :
    ∑ᶠ q, Real.log (PadicNormAbsoluteValueTheory.elimPadicNorm (some q) (adjugateEqPerm ν (J q))) ≤ V + Real.log M + Real.log ((D :
        ℝ) ^ s) := by
  have padicNormInProof_3 : ∀ q, adjugateEqPerm μ (J q) ≠ 0 := fun q h0 => hJImpl q (by rw [hν, h0, mul_zero, mul_zero])
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hClosedBallMembership : (M : ℚ) * (D : ℚ) ^ s * adjugateEqPerm μ I₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
  have hframe := (infinitePlaceIdentity_17 e he (adjugateEqPerm μ) (fun I k => f (I k)) I₀ J).symm.trans_le
    (hV _ _ (fun _ => hm) fun w => padicNormInProof_3 (e w))
  have hSupportEqBy : (support fun q => logInProof_148 (adjugateEqPerm μ) (fun I k => f (I k)) J q).Finite := by
    have hind : ∀ k : Fin s, (support fun q : Nat.Primes =>
        Real.log (PadicNormAbsoluteValueTheory.elimPadicNorm (some q) ((fun β : Fin s → Φ => f (β k)) (J q)))).Finite :=
      fun k => supportGtLog_12 bGt (fun β => f (β k)) J
    refine ((supportGtLog_12 bGt (adjugateEqPerm μ) J).union (Set.finite_iUnion hind)).subset ?_
    intro q hq
    rw [mem_support] at hq
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, mem_support, not_or, not_exists, not_not] at hno
    have hk : ¬ ∃ k, PadicNormAbsoluteValueTheory.elimPadicNorm (some q) (f (J q k)) ≠ 1 := by
      push_neg
      exact fun k => Real.eq_one_of_pos_of_log_eq_zero (valuePos_44 bGt _ (hf _)) (hno.2 k)
    exact hq (by simp only [logInProof_148, if_neg hk, hno.1, sub_zero])
  have hSupportGtLog_2 : (support fun q : Nat.Primes => -Real.log
      (PadicNormAbsoluteValueTheory.elimPadicNorm (some q) ((M : ℚ) * (D : ℚ) ^ s * adjugateEqPerm μ I₀))).Finite :=
    (supportGtLog_3 bGt hClosedBallMembership).subset fun q hq => by simpa [mem_support] using hq
  have hLogEqLogLeLog : Real.log |(((M : ℚ) * (D : ℚ) ^ s * adjugateEqPerm μ I₀ : ℚ) : ℝ)| =
      Real.log M + Real.log ((D : ℝ) ^ s) + Real.log |(adjugateEqPerm μ I₀ : ℝ)| := by
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hD' : (D : ℝ) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD.ne')
    have h1 : |(((M : ℚ) * (D : ℚ) ^ s * adjugateEqPerm μ I₀ : ℚ) : ℝ)| = (M : ℝ) *
        (D : ℝ) ^ s * |(adjugateEqPerm μ I₀ : ℝ)| := by
      push_cast
      rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    rw [h1, Real.log_mul (mul_ne_zero hM' hD') (abs_ne_zero.2 (Rat.cast_ne_zero.2 hm)),
        Real.log_mul hM' hD']
  calc ∑ᶠ q, Real.log (PadicNormAbsoluteValueTheory.elimPadicNorm (some q) (adjugateEqPerm ν (J q)))
      ≤ ∑ᶠ q, (logInProof_148 (adjugateEqPerm μ) (fun I k => f (I k)) J q +
          -Real.log (PadicNormAbsoluteValueTheory.elimPadicNorm (some q) ((M : ℚ) * (D : ℚ) ^ s * adjugateEqPerm μ I₀))) := by
        refine finsum_le_finsum ?_ ?_ fun q => logBound_664 bGt f hf μ ν hM hD I₀ hm hν J hJImpl padicNormInProof_3 q
        · exact supportGtLog_12 bGt (adjugateEqPerm ν) J
        · exact (hSupportEqBy.union hSupportGtLog_2).subset (support_add _ _)
    _ = ∑ᶠ q, logInProof_148 (adjugateEqPerm μ) (fun I k => f (I k)) J q +
          ∑ᶠ q, -Real.log (PadicNormAbsoluteValueTheory.elimPadicNorm (some q) ((M : ℚ) * (D : ℚ) ^ s * adjugateEqPerm μ I₀)) := by
        apply finsum_add_distrib
        · exact hSupportEqBy
        · exact hSupportGtLog_2
    _ = ∑ᶠ q, logInProof_148 (adjugateEqPerm μ) (fun I k => f (I k)) J q +
          Real.log |(((M : ℚ) * (D : ℚ) ^ s * adjugateEqPerm μ I₀ : ℚ) : ℝ)| := by
        rw [finsum_neg_distrib, primesEqLog_5 bGt hClosedBallMembership, neg_neg]
    _ ≤ V + Real.log M + Real.log ((D : ℝ) ^ s) := by
        rw [hLogEqLogLeLog]
        linarith

end ExplicitBounds.CountingFieldsBounds.ExplicitBoundsExpConditionCondition

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory
open Matrix ExplicitBoundsExpConditionCondition

theorem bGtDual : ExplicitBoundsExpConditionCondition := by
  classical
  intro idealNeZero bGt dual s Φ _ f μ V M ρ C inlStrictBound_2 hf hM hV hC
  by_cases hdegImpl : ∀ I, adjugateEqPerm μ I = 0
  · exact vNeMul f μ M ρ C inlStrictBound_2 hdegImpl
  push_neg at hdegImpl
  obtain ⟨I₁, hI₁⟩ := hdegImpl
  have : Nonempty (Fin s → Φ) := ⟨I₁⟩
  obtain ⟨I₀, hI₀⟩ := Finite.exists_max fun I : Fin s → Φ => |adjugateEqPerm μ I|
  have hm : adjugateEqPerm μ I₀ ≠ 0 := fun h0 =>
    hI₁ (abs_eq_zero.1 (le_antisymm (by simpa [h0] using hI₀ I₁) (abs_nonneg _)))
  obtain ⟨e, he⟩ := idealNeZero
  set D : ℕ := ∏ φ, explicitBoundsCountingFieldsBounds_6 M (f φ) with hD
  have hNNRealIdentity : 0 < D := Finset.prod_pos fun φ _ => valuePos_248 _ _
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hNNRealIdentity.ne'
  set ν : Φ → Fin s → ℚ := fun φ a => (explicitBoundsCountingFieldsBounds_6 M (f φ) : ℚ) / D *
      ((matrixInProof_342 μ I₀)⁻¹ *ᵥ μ φ) a with hν
  have hSubmoduleChartIdentity_3 : ∀ J, adjugateEqPerm ν J = (∏ k, ((explicitBoundsCountingFieldsBounds_6 M (f (J k)) : ℚ) / D)) *
      ((adjugateEqPerm μ I₀)⁻¹ * adjugateEqPerm μ J) :=
    fun J => matrixEqProd_3 μ I₀ (fun φ => (explicitBoundsCountingFieldsBounds_6 M (f φ) : ℚ) / D) J
  have hspanImpl : ∀ a, Pi.single a 1 ∈ Submodule.span ℤ (Set.range ν) := by
    intro a
    have hc0 : (explicitBoundsCountingFieldsBounds_6 M (f (I₀ a)) : ℚ) ≠ 0 :=
        by exact_mod_cast (valuePos_248 _ _).ne'
    have hdvd : explicitBoundsCountingFieldsBounds_6 M (f (I₀ a)) ∣ D :=
      Finset.dvd_prod_of_mem (fun φ => explicitBoundsCountingFieldsBounds_6 M (f φ)) (Finset.mem_univ _)
    have h1 : (Pi.single a 1 : Fin s → ℚ) =
        ((D / explicitBoundsCountingFieldsBounds_6 M (f (I₀ a)) : ℕ) : ℤ) • ν (I₀ a) := by
      ext b
      simp only [hν, matrixEqSingle_3 μ hm, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast,
          Nat.cast_div hdvd hc0]
      rw [← mul_assoc, div_mul_div_comm, mul_comm (D : ℚ) _, div_self
          (mul_ne_zero hc0 hD0), one_mul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I₀ a, rfl⟩)
  obtain ⟨C', cl, hC', hclImpl⟩ := dual s Φ ν (V + Real.log M + Real.log ((D : ℝ) ^ s)) hspanImpl
    fun J hJImpl => logBound_644 bGt e he f hf μ ν hM hNNRealIdentity I₀ hm hSubmoduleChartIdentity_3 hV J hJImpl
  obtain ⟨w, hw⟩ : ∃ w : (Fin s → Fin (ρ * D)) → Fin s → ℚ, ∀ y k, w y k = ((y k : ℕ) : ℚ) / D :=
    ⟨_, fun _ _ => rfl⟩
  have hSubtypeIdentity_2 : ∀ y φ, (w y ᵥ* (matrixInProof_342 μ I₀)⁻¹) ⬝ᵥ μ φ = w y ⬝ᵥ ((matrixInProof_342 μ I₀)⁻¹ *ᵥ μ φ) :=
    fun y φ => (Matrix.dotProduct_mulVec _ _ _).symm
  have hcard : Fintype.card (Fin C' × Fin C) < Fintype.card (Fin s → Fin (ρ * D)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hDr : (0 : ℝ) < (D : ℝ) ^ s := pow_pos (by exact_mod_cast hNNRealIdentity) s
    have hE : Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) = M * Real.exp V *
        (D : ℝ) ^ s := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hMr, Real.exp_log hDr]
      ring
    have h1 : (C' : ℝ) * C < ((ρ * D : ℕ) : ℝ) ^ s :=
      calc (C' : ℝ) * C ≤ Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) * C := by gcongr
        _ = (C * M * Real.exp V) * (D : ℝ) ^ s := by rw [hE]; ring
        _ < (ρ : ℝ) ^ s * (D : ℝ) ^ s := mul_lt_mul_of_pos_right hC hDr
        _ = ((ρ * D : ℕ) : ℝ) ^ s := by push_cast; ring
    exact_mod_cast h1
  obtain ⟨y, y', hyyImpl, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun y => (cl fun a => ((y a : ℕ) : ℤ), inlStrictBound_2 (w y ᵥ* (matrixInProof_342 μ I₀)⁻¹))) hcard
  have hcl' : cl (fun a => ((y a : ℕ) : ℤ)) = cl fun a => ((y' a : ℕ) : ℤ) := congrArg Prod.fst hF
  have hConeEqBy : inlStrictBound_2 (w y ᵥ* (matrixInProof_342 μ I₀)⁻¹) = inlStrictBound_2 (w y' ᵥ* (matrixInProof_342 μ I₀)⁻¹) :=
    congrArg Prod.snd hF
  have hself : ∀ y k, (w y ᵥ* (matrixInProof_342 μ I₀)⁻¹) ⬝ᵥ μ (I₀ k) = w y k := by
    intro y k
    rw [hSubtypeIdentity_2, matrixEqSingle_3 μ hm, dotProduct_single, mul_one]
  have hbdImpl : ∀ y φ, |(w y ᵥ* (matrixInProof_342 μ I₀)⁻¹) ⬝ᵥ μ φ| ≤ s * ρ := by
    intro y φ
    rw [hSubtypeIdentity_2, dotProduct]
    calc |∑ k, w y k * ((matrixInProof_342 μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ∑ k, |w y k *
          ((matrixInProof_342 μ I₀)⁻¹ *ᵥ μ φ) k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin s, (ρ : ℚ) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          have h1 : |w y k| ≤ ρ := by
            rw [hw, abs_of_nonneg (by positivity), div_le_iff₀ (by exact_mod_cast hNNRealIdentity)]
            exact_mod_cast (y k).isLt.le
          calc |w y k| * |((matrixInProof_342 μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ρ * 1 :=
                mul_le_mul h1 (matrixUpdateCol μ hm hI₀ φ k) (abs_nonneg _) (by positivity)
            _ = ρ := mul_one _
      _ = s * ρ := by simp
  refine ⟨w y ᵥ* (matrixInProof_342 μ I₀)⁻¹, w y' ᵥ* (matrixInProof_342 μ I₀)⁻¹,
    fun heq => hyyImpl (funext fun k => Fin.ext ?_), hConeEqBy, fun φ => ⟨hbdImpl y φ, hbdImpl y' φ⟩,
        fun φ q hq => ?_⟩
  · have h1 := congrArg (· ⬝ᵥ μ (I₀ k)) heq
    simp only [hself, hw] at h1
    exact_mod_cast (div_left_inj' hD0).1 h1
  · obtain ⟨t, ht⟩ := hclImpl _ _ hcl' φ
    have hc0 : (explicitBoundsCountingFieldsBounds_6 M (f φ) : ℚ) ≠ 0 := by exact_mod_cast (valuePos_248 _ _).ne'
    have heq : (w y ᵥ* (matrixInProof_342 μ I₀)⁻¹ - w y' ᵥ* (matrixInProof_342 μ I₀)⁻¹) ⬝ᵥ μ φ =
        (t : ℚ) / explicitBoundsCountingFieldsBounds_6 M (f φ) := by
      rw [eq_div_iff hc0, sub_dotProduct, hSubtypeIdentity_2, hSubtypeIdentity_2, ← ht]
      simp only [dotProduct, hν, hw]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast
      ring
    rw [heq, Nat.cast_ite, Nat.cast_one]
    exact padicNormIdentity_7 hq t

end ExplicitBounds.CountingFieldsBounds
