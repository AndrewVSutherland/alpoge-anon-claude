import P.NumberFieldHouses.EffectiveCurveHeights.MapRingHomIrreducible
import P.NumberFieldHouses.IdealNormBounds.EvalIdentity

noncomputable section
namespace Arithmetic.IntegralPoints
open NumberField Polynomial D.NumberFieldDenMvPolynomialCofData
open modularFormCard (varLocalHeight)

namespace NumberFieldAevalIdentityCondition_4
section
variable {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]}

def zMemRange (a N : ℕ) (G : R[X][X]) (x w : R) (i : ℕ) : R :=
  ∑ j ∈ (G.coeff i).support, (G.coeff i).coeff j * x ^ j * w ^ (2 * N * (a * N - a * i - j))

theorem factorialBound_5 (hG : DepTauCardDepData a N G) {i j : ℕ} (hi : i ≤ N) (hj : j ∈ (G.coeff i).support) :
    ∃ r, a * N = a * i + j + r := by
  have h := (le_natDegree_of_mem_supp j hj).trans (hG.wt i)
  have h2 := Nat.mul_le_mul_left a hi
  rw [Nat.mul_sub] at h
  exact ⟨a * N - a * i - j, by omega⟩

theorem matrixZModEqRange (hG : DepTauCardDepData a N G) (m0 : R) : matrixZMod a N G m0 0 = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ (G.coeff i).support,
    MvPolynomial.C ((G.coeff i).coeff j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
      MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j)) := by
  show MvPolynomial.rename _ (mvPolynomialInProof_125 a N G) = _
  rw [mvPolynomialInProof_125, sum_over_range _ (by simp), hG.deg]
  simp [sum_def]

theorem mvPolynomialEqRange_6 (hG : DepTauCardDepData a N G) (m0 x y w u1 primrecGtUnpair : R) :
    MvPolynomial.eval ![x, y, w, u1, primrecGtUnpair] (matrixZMod a N G m0 0) = ∑ i ∈ Finset.range (N + 1), zMemRange a N G x w i * y ^ i := by
  rw [matrixZModEqRange hG]
  simp only [zMemRange, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mul_right_comm]

theorem oneIdentity_331 [Nontrivial R] (hG : DepTauCardDepData a N G) (x w : R) : zMemRange a N G x w N = 1 := by
  have h : G.coeff N = C 1 := hG.deg ▸ hG.monic.coeff_natDegree
  rw [zMemRange, h, support_C one_ne_zero]
  simp

theorem finrankLeNcard (hG : DepTauCardDepData a N G) (i : ℕ) : (((G.coeff i).support.card : ℕ) : ℝ) ≤ a * N + 1 := by
  have h := (card_supp_le_succ_natDegree (G.coeff i)).trans
    (Nat.succ_le_succ ((hG.wt i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))))
  exact_mod_cast h
end

variable {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (𝓞 F)[X][X]}

theorem pNeNatDegree (hG : DepTauCardDepData a N G) {s t : F} {x w : 𝓞 F} (h : D.aevalIdentity_25 (up G) t s = 0) (hx : (x : F) = t * (w : F) ^ (2 * N)) :
    ∑ i ∈ Finset.range (N + 1), algebraMap (𝓞 F) F (zMemRange a N G x w i) * (s * (w : F) ^ (2 * N * a)) ^ i = 0 := by
  rw [D.aevalIdentity_25, eval_map, eval₂_eq_sum_range, hG.deg, eval_finset_sum] at h
  rw [← mul_zero ((w : F) ^ (2 * N * (a * N))), ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eval_mul, eval_pow, eval_C, coe_mapRingHom, eval_map, eval₂_eq_sum, sum_def, zMemRange, map_sum, Finset.sum_mul,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨r, hr⟩ := factorialBound_5 hG (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hj
  rw [map_mul, map_mul, map_pow, map_pow, show a * N - a * i - j = r by omega, hr,
    show algebraMap (𝓞 F) F x = _ from hx, show algebraMap (𝓞 F) F w = (w : F) from rfl]
  ring

theorem houseLeExp_10 (hG : DepTauCardDepData a N G) {Λ L : ℝ} (hB : Bd G Λ) {x w : 𝓞 F} (hx : varLocalHeight x ≤ L) (hw : 2 * N * varLocalHeight w ≤ L)
    {i : ℕ} (hi : i ≤ N) :
    house ((zMemRange a N G x w i : 𝓞 F) : F) ≤ (a * N + 1) * (Real.exp Λ * (Real.exp L ^ a) ^ (N - i)) := by
  refine (houseLeCard_2 _ _ fun j hj => ?_).trans (mul_le_mul_of_nonneg_right (finrankLeNcard hG i) (by positivity))
  obtain ⟨r, hr⟩ := factorialBound_5 hG hi hj
  have h1 : house ((w : F) ^ (2 * N)) ≤ Real.exp L := by
    rw [house_pow]
    refine (pow_le_pow_left₀ (house_nonneg _) (houseLeExp w) _).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by exact_mod_cast hw)
  rw [show a * N - a * i - j = r by omega, ← pow_mul, Nat.mul_sub, show a * N - a * i = j + r by omega, pow_add,
    pow_mul, ← mul_assoc]
  push_cast
  refine (house_mul_le _ _).trans (mul_le_mul ((house_mul_le _ _).trans (mul_le_mul
    ((houseLeExp _).trans (Real.exp_le_exp.2 (hB i j))) ?_ (house_nonneg _) (by positivity))) ?_
    (house_nonneg _) (by positivity)) <;> rw [house_pow]
  · exact pow_le_pow_left₀ (house_nonneg _) ((houseLeExp x).trans (Real.exp_le_exp.2 hx)) _
  · exact pow_le_pow_left₀ (house_nonneg _) h1 _

theorem houseBound_38 (k : 𝓞 F) (d μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.monomial d k).coeff μ : 𝓞 F) : F) ≤ house (k : F) := by
  classical
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact le_rfl
  · simp [NumberField.house]

end NumberFieldAevalIdentityCondition_4

open NumberFieldAevalIdentityCondition_4 in
theorem leTransLogNonneg : NumberFieldAevalIdentityCondition_4 := by
  intro a N F _ _ G s t x w u1 primrecGtUnpair m0 Λ L ha hN hG hB hptImpl hx hm hxL hValuePos_33 hValuationSubring
  have hΛ : 0 ≤ Λ := le_trans (Real.log_nonneg (le_max_left 1 _)) hValuationSubring
  have hL : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left 1 _)) hxL
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by linarith) ha'
  have hb : (N : ℝ) + a * N ≤ algebraMapIdentity a N 1 := by unfold algebraMapIdentity; push_cast; nlinarith
  have hc : ((N : ℝ) + 1) * (a * N + 1) ≤ Real.exp (algebraMapIdentity a N 1) := by
    refine le_trans ?_ (Real.exp_le_exp.2 hb)
    rw [Real.exp_add]
    exact mul_le_mul (Real.add_one_le_exp _) (Real.add_one_le_exp _) (by positivity) (by positivity)
  have hE := Real.one_le_exp hΛ
  have oneLeExpExp := pNeNatDegree hG hptImpl hx
  have hPolynomialIdentity_9 := oneLeExpExp
  rw [Finset.sum_range_succ, oneIdentity_331 hG, map_one, one_mul, add_comm] at hPolynomialIdentity_9
  have hint : IsIntegral (𝓞 F) (s * (w : F) ^ (2 * N * a)) := by
    refine ⟨X ^ N + ∑ i : Fin N, C (zMemRange a N G x w i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    rw [Finset.sum_range] at hPolynomialIdentity_9
    simpa [eval₂_finset_sum] using hPolynomialIdentity_9
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hy] at oneLeExpExp hPolynomialIdentity_9
  refine ⟨y, logBound_21 _ (by nlinarith) ?_, Fin.forall_fin_two.2 ⟨⟨?_, fun μ => ?_, ?_⟩, ?_, fun μ => ?_, ?_⟩⟩
  · refine Arithmetic.F.NormEqProdEmbeddingsHxyTheory.heightLeFinrank_4 _ (by positivity) fun φ => ?_
    have hφ := congrArg φ hPolynomialIdentity_9
    simp only [map_add, map_sum, map_zero, map_mul, map_pow] at hφ
    refine (normLeMax (μ := (a * N + 1) * Real.exp Λ * Real.exp L ^ a) (by omega) (by positivity) _ _
      (fun i hi => ?_) hφ).trans ?_
    · refine (Arithmetic.F.NormEqProdEmbeddingsHxyTheory.normLeHouse _ φ).trans ((houseLeExp_10 hG hB hxL hValuePos_33 hi.le).trans ?_)
      rw [mul_pow _ (_ ^ a), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by nlinarith) (by omega)) (by positivity)
    · rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      have : 0 ≤ Real.exp L ^ a * Real.exp Λ := by positivity
      nlinarith
  · rw [matrixZModEqRange hG]
    refine MvPolynomial.totalDegree_finsetSum_le fun i hi => MvPolynomial.totalDegree_finsetSum_le fun j hj => ?_
    obtain ⟨r, hr⟩ := factorialBound_5 hG (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hj
    refine (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add_right ((MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _)) _).trans ?_)
    simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow]
    rw [show a * N - a * i - j = r by omega, show 2 * a * N ^ 2 = 2 * N * (a * N) by ring, hr]
    nlinarith [Nat.le_mul_of_pos_left i ha]
  · refine logBound_21 _ (by linarith) ?_
    rw [matrixZModEqRange hG, MvPolynomial.coeff_sum]
    refine (houseLeCard_2 (B := (a * N + 1) * Real.exp Λ) _ _ fun i _ => ?_).trans ?_
    · rw [MvPolynomial.coeff_sum]
      refine (houseLeCard_2 _ _ fun j _ => ?_).trans (mul_le_mul_of_nonneg_right (finrankLeNcard hG i) (by positivity))
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul, mul_one]
      exact (houseBound_38 _ _ _).trans ((houseLeExp _).trans (Real.exp_le_exp.2 (hB i j)))
    · rw [Finset.card_range, Real.exp_add]
      push_cast
      nlinarith
  · apply IsFractionRing.injective (𝓞 F) F
    rw [mvPolynomialEqRange_6 hG, map_zero, ← oneLeExpExp]
    simp only [map_sum, map_mul, map_pow]
  · have h2 : 2 ≤ 2 * a * N ^ 2 := by nlinarith [Nat.mul_le_mul ha (Nat.one_le_pow 2 N (by omega))]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
      (max_le ?_ ?_)) ?_)
    · rw [MvPolynomial.totalDegree_C]; omega
    all_goals
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
  · have hHouseEqHouseIntCast : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
    have ecInProof_2 : ∀ i j : Fin 5,
        house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤ 1 := by
      intro i j
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      exact (houseBound_38 _ _ _).trans hHouseEqHouseIntCast.le
    have hC := (houseBound_38 m0 0 μ).trans ((houseLeExp _).trans (Real.exp_le_exp.2 hValuationSubring))
    refine logBound_21 _ (by linarith) ?_
    show house (((MvPolynomial.monomial 0 m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F) ≤ _
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, Real.exp_add]
    push_cast
    refine ((houseBound_4 _ _).trans (add_le_add ((houseBound_4 _ _).trans (add_le_add hC (ecInProof_2 3 0)))
      (ecInProof_2 4 2))).trans ?_
    have : 3 ≤ Real.exp (algebraMapIdentity a N 1) := by linarith [Real.add_one_le_exp (algebraMapIdentity a N 1)]
    nlinarith
  · simp [matrixZMod, hm]

end Arithmetic.IntegralPoints
