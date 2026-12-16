import P.EffectiveAbelianVarieties.ThetaNullHeights.LiftConditionLiftCondition
import P.EffectiveAbelianVarieties.QExpansionSystems.DegreeMvPowerSeriesConditionCongr
import P.EffectiveAbelianVarieties.QExpansionSystems.TermIsOfFinOrder
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.InrBound
import P.EffectiveAbelianVarieties.ThetaValueHeights.TermPosDef

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftLiftConditionCondition_5

open MvPolynomial Matrix Arithmetic.AbelianHeights Arithmetic.AbelianHeights.ThetaNullHeight ExplicitAbelianVarieties QExpansionSystems ThetaCharacteristics.K
open scoped Nat

variable {g M : ℕ}

theorem prodIdentity_88 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M) :
    prodCexp s M τ 0 c = ex (ofRealIdentity (mvPolynomialEqAeval c).1 ⬝ᵥ ofRealIdentity (mvPolynomialEqAeval c).2) *
      ∑' l, (s.map fun j => mvPolynomialPolynomial_4 (mvPolynomialEqAeval c) l j).prod * term τ (mvPolynomialEqAeval c) l := by
  rw [prodCexp, prodCexp_2, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have hu : (fun j => (((l j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) = mvPolynomialPolynomial_4 (mvPolynomialEqAeval c) l := by
    funext j
    simp [mvPolynomialPolynomial_4, mvPolynomialEqAeval]
  have h1 : prodInProof s (fun j => (l j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) =
      (s.map fun j => mvPolynomialPolynomial_4 (mvPolynomialEqAeval c) l j).prod := by
    rw [prodInProof, ← hu]
  have h2 : cexpInProof τ (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
      (fun j => (l j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) = ex (ofRealIdentity (mvPolynomialEqAeval c).1 ⬝ᵥ ofRealIdentity (mvPolynomialEqAeval c).2) * term τ (mvPolynomialEqAeval c) l := by
    rw [cexpInProof, hu, term, ex, ex, ← Complex.exp_add]
    congr 1
    simp only [dotProduct, mvPolynomialPolynomial_4, mvPolynomialEqAeval, ofRealIdentity, Pi.zero_apply, zero_add, mul_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [h1, h2]
  ring

theorem isOfFinOrderInProof_5 (c : CharZeroDerivationRankGermData g M) : IsOfFinOrder (ex (ofRealIdentity (mvPolynomialEqAeval c).1 ⬝ᵥ ofRealIdentity (mvPolynomialEqAeval c).2)) := by
  have h := isOfFinOrderPhase c 0
  convert h using 3
  funext i
  simp [ofRealIdentity]

theorem matrixGtMultiset (s : Multiset (Fin g)) (c : CharZeroDerivationRankGermData g M) :
    DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixInProof_94 M ξ)} (Multiset.card s + 2 * g) fun ξ =>
      (M : ℂ) ^ Multiset.card s * prodCexp s M (matrixInProof_94 M ξ) 0 c := by
  have key := addGtTerm (A := Multiset.card s) c (p := fun v => (s.map v).prod)
    (w := fun l => (s.map fun j => (M : ℂ) * mvPolynomialPolynomial_4 (mvPolynomialEqAeval c) l j).prod) (fun v n h => ?_) (fun v l h => ?_)
    fun Ω h => ?_
  · refine (key.mulGt_2 (isOfFinOrderInProof_5 c)).congr fun ξ _ => ?_
    rw [prodIdentity_88]
    simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, mul_assoc, tsum_mul_left]
    ring
  · induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Int.natAbs_mul, Multiset.card_cons, pow_succ, mul_comm]
      exact Nat.mul_le_mul ih ((h a).trans (Nat.le_add_right n 2))
  · rw [Int.cast_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun j _ => by simp [h j])
  · refine ((summableGtProd h.2 (mvPolynomialEqAeval c) s.toList).of_norm.mul_left ((M : ℂ) ^ Multiset.card s)).congr
      fun l => ?_
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    ring

theorem prodLeMultiset_5 {ι : Type} {s : Multiset ι} {f : ι → ℂ} {T : ℝ} (h : ∀ i ∈ s, ‖f i‖ ≤ T) :
    ‖(s.map f).prod‖ ≤ T ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    have ha := h a (Multiset.mem_cons_self a s)
    exact mul_le_mul ha (ih fun i hi => h i (Multiset.mem_cons_of_mem hi)) (norm_nonneg _)
      ((norm_nonneg _).trans ha)

theorem multisetGt (s : Multiset (Fin g)) :
    ExpCondition fun x : Fin g → ℝ => (((Multiset.card s : ℕ) : ℂ) ^ Multiset.card s)⁻¹ *
      (s.map fun j => ((x j : ℝ) : ℂ)).prod := by
  intro x
  set k := Multiset.card s
  set T := ∑ i, |x i|
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ‖(s.map fun j => ((x j : ℝ) : ℂ)).prod‖ ≤ T ^ k := prodLeMultiset_5 fun j _ => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg (x i)) (Finset.mem_univ j)
  have hk0Impl : (0 : ℝ) < (k : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    · positivity
  have h2 : T ^ k ≤ (k : ℝ) ^ k * Real.exp T := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simpa [h0] using Real.one_le_exp hT
    · have hk : (0 : ℝ) < k := by exact_mod_cast h0
      have h3 : T / k ≤ Real.exp (T / k) := by linarith [Real.add_one_le_exp (T / k)]
      calc T ^ k = (k : ℝ) ^ k * (T / k) ^ k := by rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hk.ne')]
        _ ≤ (k : ℝ) ^ k * Real.exp (T / k) ^ k := by gcongr
        _ = (k : ℝ) ^ k * Real.exp T := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hk.ne']
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hk0Impl]
  exact h1.trans h2

theorem prodCexpLeMultiset {K : ℕ} (hK : 0 < K) (s : Multiset (Fin g)) (c : CharZeroDerivationRankGermData g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (mvPowerSeriesPderiv : PhaseCondition_2 (1 / (K : ℝ)) Ω) :
    ‖prodCexp s M Ω 0 c‖ ≤ (Multiset.card s : ℝ) ^ Multiset.card s * 12 ^ (K * g) := by
  set k := Multiset.card s
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hA : HermiteCondition K Ω := fun x => by
    have h := mul_le_mul_of_nonneg_left (mvPowerSeriesPderiv x) hK'.le
    rw [← mul_assoc, mul_one_div_cancel hK'.ne', one_mul] at h
    have e : ∑ i, x i ^ 2 = x ⬝ᵥ x := by simp [dotProduct, sq]
    rw [e]
    exact h
  have hm : ∀ l : Fin g → ℤ, (0 : ℝ) ≤ hermiteInProof_2 Ω fun i => (mvPolynomialEqAeval c).1 i + l i := fun l => by
    refine le_trans ?_ (mvPowerSeriesPderiv fun i => (mvPolynomialEqAeval c).1 i + l i)
    refine mul_nonneg (by positivity) ?_
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hb := hA.inrBound_2 (multisetGt s) (mvPolynomialEqAeval c) hm
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one, Fintype.card_fin] at hb
  have hk : ((k : ℂ)) ^ k ≠ 0 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    · exact pow_ne_zero _ (by exact_mod_cast h0.ne')
  have e : prodCexp s M Ω 0 c = ex (ofRealIdentity (mvPolynomialEqAeval c).1 ⬝ᵥ ofRealIdentity (mvPolynomialEqAeval c).2) * (((k : ℂ)) ^ k *
      hermiteInProof_4 Ω (mvPolynomialEqAeval c) fun x => (((k : ℕ) : ℂ) ^ k)⁻¹ * (s.map fun j => ((x j : ℝ) : ℂ)).prod) := by
    rw [prodIdentity_88, termGt]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
    congr 1
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun j _ => by simp [mvPolynomialPolynomial_4])
  have h0 : ‖ex (ofRealIdentity (mvPolynomialEqAeval c).1 ⬝ᵥ ofRealIdentity (mvPolynomialEqAeval c).2)‖ = 1 := by simp [normEqExp_2, dotProductEq]
  rw [e, norm_mul, h0, one_mul, norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem matrixLeFactorial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {B : ℝ} (h : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ n ! * B ^ n := by
  rw [det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hp : ∀ σ : Equiv.Perm (Fin n), ‖∏ i, A (σ i) i‖ ≤ B ^ n := fun σ => by
    rw [norm_prod]
    calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : Fin n, B := by gcongr with i; exact h _ _
      _ = B ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htermImpl : ∀ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ B ^ n := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
    · rw [one_smul]
      exact hp σ
    · rw [Units.neg_smul, one_smul, norm_neg]
      exact hp σ
  calc ∑ σ, ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n :=
        Finset.sum_le_sum fun σ _ => htermImpl σ
    _ = n ! * B ^ n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

def adjugateInProof_4 (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → EvenCarrier g M) × Fin g) (l : Fin g) : ℂ :=
  (of fun i j => prodCexp_4 τ (q.1 i) j)ᵀ.adjugate q.2 l

theorem mvPolynomialEqAdjugate (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → EvenCarrier g M) × Fin g) :
    mvPolynomialInProof_264 τ q = ∑ l, C (adjugateInProof_4 τ q l) * X l := by
  set A : Matrix (Fin g) (Fin g) ℂ := of fun i j => prodCexp_4 τ (q.1 i) j
  have hB : (of fun i l => C (prodCexp_4 τ (q.1 i) l) : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ)) =
      ((C : ℂ →+* MvPolynomial (Fin g) ℂ).mapMatrix Aᵀ)ᵀ := rfl
  rw [mvPolynomialInProof_264, hB, updateRow_transpose, det_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec,
    ← RingHom.map_adjugate]
  rfl

theorem adjugateEqUpdateRow (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → EvenCarrier g M) × Fin g)
    (l : Fin g) : (M : ℂ) ^ (g - 1) * adjugateInProof_4 τ q l =
      (((M : ℂ) • (of fun i j => prodCexp_4 τ (q.1 i) j)ᵀ).updateRow l (Pi.single q.2 1)).det := by
  rw [← adjugate_apply, adjugate_smul, Fintype.card_fin]
  rfl

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftLiftConditionCondition_5
