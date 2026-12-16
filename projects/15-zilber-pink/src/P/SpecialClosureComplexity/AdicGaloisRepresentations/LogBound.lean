import Mathlib
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries
import P.SpecialClosureComplexity.HilbertFunctionBounds.OfNatLeCastRingHom
import P.PureShimuraVarieties.AdelicGaloisAction.IsAlgebraicFinrankBoundMap
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations
open Matrix

section
open Polynomial

theorem pEqMonic (p : ℤ[X]) (hp : p.Monic) : ∃ (k : ℕ) (h : ℤ[X]), p = X ^ k * h ∧ h.Monic ∧ h.coeff 0 ≠ 0 := by
  obtain ⟨h, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.ne_zero 0
  rw [map_zero, sub_zero] at e n
  exact ⟨_, h, e, (monic_X.pow _).of_mul_monic_left (e ▸ hp), fun z => n (X_dvd_iff.2 z)⟩

theorem castRingHomLePow {p : ℤ[X]} {c C : ℕ} (hd : p.natDegree ≤ c) (hc : ∀ i, |p.coeff i| ≤ C) {μ : ℂ} {B : ℕ} (hμ : ‖μ‖ ≤ B) :
    ‖(p.map (Int.castRingHom ℂ)).eval μ‖ ≤ ((c : ℝ) + 1) * C * ((B : ℝ) + 1) ^ c := by
  rw [eval_map, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd) μ]
  refine (norm_sum_le _ _).trans ?_
  have b0Impl : (0 : ℝ) ≤ B := B.cast_nonneg
  have : ∀ i ∈ Finset.range (c + 1), ‖(Int.castRingHom ℂ) (p.coeff i) * μ ^ i‖ ≤ C * ((B : ℝ) + 1) ^ c := fun i hi => by
    rw [norm_mul, norm_pow, eq_intCast, Complex.norm_intCast]
    refine mul_le_mul (by exact_mod_cast hc i) ((pow_le_pow_left₀ (norm_nonneg _) (hμ.trans (by linarith)) i).trans
      (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))) (by positivity) (by positivity)
  refine (Finset.sum_le_sum this).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

theorem evalRingHomEqEval (P : ℤ[X][X]) (q : ℤ[X]) (t : ℤ) (μ : ℂ) :
    ((P.map (evalRingHom t) - C (q.eval t)).map (Int.castRingHom ℂ)).eval μ =
      (SpecialClosureComplexity.MaxStepsIsLeTheory.ev P μ).eval (t : ℂ) - (q.map (Int.castRingHom ℂ)).eval (t : ℂ) := by
  rw [Polynomial.map_sub, eval_sub, map_C, eval_C, eval_intCast_map, Int.cast_id]
  congr 1
  exact RingHom.congr_fun (f := (evalRingHom μ).comp ((mapRingHom (Int.castRingHom ℂ)).comp (mapRingHom (evalRingHom t))))
    (g := (evalRingHom (t : ℂ)).comp ((evalRingHom (C μ)).comp (mapRingHom (mapRingHom (Int.castRingHom ℂ)))))
    (ringHom_ext' (ringHom_ext' (RingHom.ext_int _ _) (by simp)) (by simp)) P

theorem evalRingHomEqEval_2 {R : Type} [CommRing R] (φ : ℤ →+* R) (P : ℤ[X][X]) (q : ℤ[X]) (t : ℤ) :
    (P.map (evalRingHom t) - C (q.eval t)).map φ = P.map (eval₂RingHom φ (φ t)) - C (q.eval₂ φ (φ t)) := by
  have e : φ.comp (evalRingHom t) = eval₂RingHom φ (φ t) := ringHom_ext (fun a => by simp) (by simp)
  rw [Polynomial.map_sub, map_C, Polynomial.map_map, e]
  exact congrArg (_ - C ·) (RingHom.congr_fun e q)
end

theorem normBoundInProof_218 {n l : ℕ} [Fact l.Prime] {R : FlipCondition n ℚ_[l]} (hR : ∀ i j, ‖R i j‖ ≤ 1) (z : MatrixMvPolynomialCondition n ℚ_[l]) : ‖R *ᵥ z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => by
    simp only [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg z) fun j _ =>
      (norm_mul_le _ _).trans ((mul_le_mul (hR i j) (norm_le_pi_norm z j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem normBoundInProof_47 {n l : ℕ} [Fact l.Prime] (S PrImpl : FlipCondition n ℚ_[l]) (K V IsIntegralSubgroupCondition M : FlipCondition n ℤ) (cardLeIntermediateField ρ : ℤ) (hq : cardLeIntermediateField ≠ 0) (hρ : ρ ≠ 0)
    (hS : (cardLeIntermediateField : ℚ_[l]) • (S - 1) = IsIntegralSubgroupCondition.map (Int.castRingHom ℚ_[l]))
    (hP : (ρ : ℚ_[l]) • (1 - PrImpl) = M.map (Int.castRingHom ℚ_[l]))
    (hK : V * IsIntegralSubgroupCondition * M = K * M) (hdetImpl : ¬ (l : ℤ) ∣ K.det) (hSP : S * PrImpl = PrImpl) (x : MatrixMvPolynomialCondition n ℚ_[l]) :
    ‖x - PrImpl *ᵥ x‖ ≤ ‖S *ᵥ x - x‖ := by
  let ι : ℤ_[l] →+* ℚ_[l] := PadicInt.Coe.ringHom
  let intermediateFieldAlgebraicClosure := K.map (Int.castRingHom ℤ_[l])
  have hu : IsUnit intermediateFieldAlgebraicClosure.det := by
    have e : intermediateFieldAlgebraicClosure.det = ((K.det : ℤ) : ℤ_[l]) := (RingHom.map_det (Int.castRingHom ℤ_[l]) K).symm
    rw [e, PadicInt.isUnit_iff]
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => hdetImpl ((PadicInt.norm_int_lt_one_iff_dvd _).1 h))
  have spanBoundSubmodule : ∀ Z : FlipCondition n ℤ, (Z.map (Int.castRingHom ℤ_[l])).map ι = Z.map (Int.castRingHom ℚ_[l]) := fun Z =>
    Matrix.ext fun i j => by simp [ι]
  let R : FlipCondition n ℚ_[l] := (cardLeIntermediateField : ℚ_[l]) • ((intermediateFieldAlgebraicClosure⁻¹ * V.map (Int.castRingHom ℤ_[l])).map ι)
  have hR : ∀ i j, ‖R i j‖ ≤ 1 := fun i j => by
    simp only [R, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, norm_mul]
    exact (mul_le_mul (Padic.norm_int_le_one cardLeIntermediateField) (PadicInt.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have e1 : (S - 1) * (1 - PrImpl) = S - 1 := by rw [mul_sub, mul_one, sub_mul, one_mul, hSP, sub_self, sub_zero]
  have ackBound_4 : (ρ : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 hρ
  have e2 : 1 - PrImpl = (ρ : ℚ_[l])⁻¹ • M.map (Int.castRingHom ℚ_[l]) := by rw [← hP, smul_smul, inv_mul_cancel₀ ackBound_4, one_smul]
  have e3Impl : (intermediateFieldAlgebraicClosure⁻¹).map ι * intermediateFieldAlgebraicClosure.map ι = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu, Matrix.map_one _ (map_zero ι) (map_one ι)]
  have q0 : (cardLeIntermediateField : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 hq
  have e0 : S - 1 = (cardLeIntermediateField : ℚ_[l])⁻¹ • IsIntegralSubgroupCondition.map (Int.castRingHom ℚ_[l]) := by rw [← hS, smul_smul, inv_mul_cancel₀ q0, one_smul]
  have key : R * (S - 1) = 1 - PrImpl := by
    calc R * (S - 1) = R * (S - 1) * (1 - PrImpl) := by rw [mul_assoc, e1]
      _ = (ρ : ℚ_[l])⁻¹ • ((intermediateFieldAlgebraicClosure⁻¹).map ι * (V * IsIntegralSubgroupCondition * M).map (Int.castRingHom ℚ_[l])) := by
          rw [e0, e2]
          simp only [R, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.map_mul, spanBoundSubmodule, mul_assoc]
          congr 1
          field_simp
      _ = 1 - PrImpl := by rw [hK, Matrix.map_mul, ← spanBoundSubmodule K, ← mul_assoc, e3Impl, one_mul, e2]
  have h1 : (S - 1) *ᵥ x = S *ᵥ x - x := by rw [sub_mulVec, one_mulVec]
  calc ‖x - PrImpl *ᵥ x‖ = ‖R *ᵥ (S *ᵥ x - x)‖ := by rw [← h1, mulVec_mulVec, key, sub_mulVec, one_mulVec]
    _ ≤ _ := normBoundInProof_218 hR _

section
open Polynomial

theorem prodLeMultiset_9 {s : Multiset ℂ} {Bd : ℝ} (h1 : 0 ≤ Bd) (h : ∀ a ∈ s, ‖a‖ ≤ Bd) :
    ‖(s.map fun a => (0 : ℂ) - a).prod‖ ≤ Bd ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    calc _ ≤ Bd * Bd ^ Multiset.card s := mul_le_mul (by rw [zero_sub, norm_neg]; exact h a (Multiset.mem_cons_self a s))
          (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)) (norm_nonneg _) h1
      _ = _ := by ring

theorem castRingHomBound {n : ℕ} (A : FlipCondition n ℤ) (S : Set ℂ) (hS : S.Finite)
    (ex : ∀ M1Impl M2 : FlipCondition n ℂ, (∀ μ ∈ S, ∀ v, A.map (Int.castRingHom ℂ) *ᵥ v = μ • v → M1Impl *ᵥ v = M2 *ᵥ v) → M1Impl = M2)
    (y : ℤ[X]) (hy : ∀ μ ∈ S, (y.map (Int.castRingHom ℂ)).eval μ = 0 ↔ μ = 0) :
    ∃ (ρ : ℤ) (V : FlipCondition n ℤ), ρ ≠ 0 ∧ (V * aeval A y) * (V * aeval A y) = ρ • (V * aeval A y) ∧
      A * (ρ • 1 - V * aeval A y) = 0 ∧ ∀ Bd : ℝ, 1 ≤ Bd → (∀ μ ∈ S, ‖(y.map (Int.castRingHom ℂ)).eval μ‖ ≤ Bd) →
        |(ρ : ℝ)| ≤ Bd ^ n := by
  set ι := Int.castRingHom ℂ
  set Z := aeval A y
  have hZc : Z.map ι = aeval (A.map ι) (y.map ι) := SpecialClosureComplexity.MaxStepsIsLeTheory.aevalIdentity_7 ι A y
  obtain ⟨k, h, hχ, hm, h0⟩ := pEqMonic Z.charpoly (charpoly_monic Z)
  set ρ := h.coeff 0
  set V : FlipCondition n ℤ := -aeval Z h.divX
  set pointSubmodule_2 : ℂ → ℂ := fun μ => (y.map ι).eval μ
  have ev : ∀ μ v, A.map ι *ᵥ v = μ • v → Z.map ι *ᵥ v = pointSubmodule_2 μ • v := fun μ v e => by
    rw [hZc]; exact SpecialClosureComplexity.MaxStepsIsLeTheory.spanBound_5 e _
  have hc : (Z.map ι).charpoly = X ^ k * h.map ι := by rw [charpoly_map, hχ, Polynomial.map_mul, Polynomial.map_pow, map_X]
  have oneLeExpExp : ∀ μ ∈ S, ∀ v, v ≠ 0 → A.map ι *ᵥ v = μ • v → μ ≠ 0 → (h.map ι).eval (pointSubmodule_2 μ) = 0 := fun μ m v z e n => by
    have t := SpecialClosureComplexity.MaxStepsIsLeTheory.spanBound_5 (ev μ v e) (Z.map ι).charpoly
    rw [aeval_self_charpoly, zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    rw [hc, eval_mul, eval_pow, eval_X] at t'
    exact (mul_eq_zero.1 t').resolve_left (pow_ne_zero _ (mt (hy μ m).1 n))
  have hd : ∀ w : ℂ, (h.map ι).eval w = w * (h.divX.map ι).eval w + ρ := fun w => by
    conv_lhs => rw [← X_mul_divX_add h]
    simp [ρ]
  have hM : ∀ μ v, A.map ι *ᵥ v = μ • v → (V * Z).map ι *ᵥ v = ((ρ : ℂ) - (h.map ι).eval (pointSubmodule_2 μ)) • v := fun μ v e => by
    have eVImpl : V.map ι = -aeval (Z.map ι) (h.divX.map ι) := by
      rw [Matrix.map_neg _ (map_neg ι), SpecialClosureComplexity.MaxStepsIsLeTheory.aevalIdentity_7]
    rw [Matrix.map_mul, ← mulVec_mulVec, ev μ v e, mulVec_smul, eVImpl, neg_mulVec, SpecialClosureComplexity.MaxStepsIsLeTheory.spanBound_5 (ev μ v e), hd, smul_neg,
      smul_smul, ← neg_smul]
    congr 1; ring
  have mv : ∀ μ ∈ S, ∀ v, v ≠ 0 → A.map ι *ᵥ v = μ • v →
      ((ρ : ℂ) - (h.map ι).eval (pointSubmodule_2 μ) = 0 ∧ μ = 0) ∨ ((ρ : ℂ) - (h.map ι).eval (pointSubmodule_2 μ) = ρ ∧ μ ≠ 0) := fun μ m v z e => by
    by_cases n : μ = 0
    · left; refine ⟨?_, n⟩
      rw [show pointSubmodule_2 μ = 0 from (hy μ m).2 n, hd, zero_mul, zero_add, sub_self]
    · right; exact ⟨by rw [oneLeExpExp μ m v z e n, sub_zero], n⟩
  have inj : Function.Injective fun M : FlipCondition n ℤ => M.map ι := Matrix.map_injective (Int.castRingHom ℂ).injective_int
  refine ⟨ρ, V, h0, inj (ex ((V * Z * (V * Z)).map ι) ((ρ • (V * Z)).map ι) fun μ m v e => ?_),
    inj (ex ((A * (ρ • 1 - V * Z)).map ι) ((0 : FlipCondition n ℤ).map ι) fun μ m v e => ?_), fun Bd b1Impl hb => ?_⟩
  · obtain rfl | z := eq_or_ne v 0
    · simp
    rw [Matrix.map_mul, ← mulVec_mulVec, hM μ v e, mulVec_smul, hM μ v e, smul_smul,
      show (ρ • (V * Z)).map ι = (ρ : ℂ) • (V * Z).map ι from Matrix.ext fun i j => by
        rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, smul_eq_mul, map_mul, eq_intCast], smul_mulVec, hM μ v e, smul_smul]
    rcases mv μ m v z e with ⟨t, -⟩ | ⟨t, -⟩ <;> rw [t] <;> ring_nf
  · obtain rfl | z := eq_or_ne v 0
    · simp
    rw [Matrix.map_zero _ (map_zero ι), zero_mulVec, Matrix.map_mul, ← mulVec_mulVec,
      show (ρ • 1 - V * Z).map ι = (ρ : ℂ) • 1 - (V * Z).map ι from Matrix.ext fun i j => by
        rw [Matrix.map_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, map_sub,
          smul_eq_mul, smul_eq_mul, map_mul, eq_intCast, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp, sub_mulVec, smul_mulVec, one_mulVec, hM μ v e, ← sub_smul,
      mulVec_smul, e, smul_smul]
    rcases mv μ m v z e with ⟨t, t'⟩ | ⟨t, t'⟩
    · rw [t', mul_zero, zero_smul]
    · rw [t, sub_self, zero_mul, zero_smul]
  have hspImpl := IsAlgClosed.splits (h.map ι)
  have hrtImpl : ∀ ν ∈ (h.map ι).roots, ‖ν‖ ≤ Bd := fun ν hν => by
    have tendstoGtAtTop : (h.map ι).eval ν = 0 := (mem_roots (hm.map ι).ne_zero).1 hν
    have r1 : (Z.map ι).charpoly.eval ν = 0 := by rw [hc, eval_mul, tendstoGtAtTop, mul_zero]
    rw [eval_charpoly] at r1
    obtain ⟨v, z, hvImpl⟩ := Matrix.exists_mulVec_eq_zero_iff.2 r1
    have e : Z.map ι *ᵥ v = ν • v := by
      rw [sub_mulVec, sub_eq_zero] at hvImpl
      rw [← hvImpl]; funext i; simp [mulVec_diagonal]
    let Φ : ℂ[X] := ∏ rr ∈ hS.toFinset, (X - C (pointSubmodule_2 rr))
    have h1 : aeval (Z.map ι) Φ = 0 := ex _ _ fun μ m w e' => by
      rw [SpecialClosureComplexity.MaxStepsIsLeTheory.spanBound_5 (ev μ w e'), zero_mulVec, eval_prod]
      rw [Finset.prod_eq_zero (hS.mem_toFinset.2 m) (by simp), zero_smul]
    have h2 := SpecialClosureComplexity.MaxStepsIsLeTheory.spanBound_5 e Φ
    rw [h1, zero_mulVec] at h2
    have h3 := (smul_eq_zero.1 h2.symm).resolve_right z
    rw [eval_prod, Finset.prod_eq_zero_iff] at h3
    obtain ⟨rr, m, t⟩ := h3
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at t
    exact t ▸ hb rr (hS.mem_toFinset.1 m)
  have e0 : (ρ : ℂ) = ((h.map ι).roots.map fun a => (0 : ℂ) - a).prod := by
    rw [← hspImpl.eval_eq_prod_roots_of_monic (hm.map ι) 0, ← coeff_zero_eq_eval_zero, coeff_map]
    rfl
  have c1 : Multiset.card (h.map ι).roots ≤ n := by
    rw [splits_iff_card_roots.1 hspImpl, natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int]
    have := charpoly_natDegree_eq_dim Z
    rw [hχ, (monic_X.pow k).natDegree_mul hm, natDegree_X_pow, Fintype.card_fin] at this
    omega
  calc |(ρ : ℝ)| = ‖(ρ : ℂ)‖ := (Complex.norm_intCast ρ).symm
    _ ≤ Bd ^ Multiset.card (h.map ι).roots := e0 ▸ prodLeMultiset_9 (by linarith) hrtImpl
    _ ≤ Bd ^ n := pow_le_pow_right₀ b1Impl c1
end

section
open Polynomial SpecialClosureComplexity.MaxStepsIsLeTheory PureShimura.L
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)

theorem kLePow (K B : ℕ) : K ≤ (B + 2) ^ K := K.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) K)

theorem evalNormNatCast {p : ℤ[X]} {c C : ℕ} (hd : p.natDegree ≤ c) (hc : ∀ i, |p.coeff i| ≤ C) {z c' : ℕ} (hz : z ≤ c') :
    |p.eval (z : ℤ)| ≤ ((c + 1) * C * (c' + 1) ^ c : ℕ) := by
  have t := castRingHomLePow hd hc (μ := (z : ℂ)) (B := c') (by rw [Complex.norm_natCast]; exact_mod_cast hz)
  rw [show ((z : ℂ)) = (((z : ℤ) : ℤ) : ℂ) by push_cast; rfl, eval_intCast_map, eq_intCast, Complex.norm_intCast] at t
  exact_mod_cast t

theorem aevalEqEval_18 (p : ℤ[X]) (t : ℤ) : aeval (t : ℚ) p = ((p.eval t : ℤ) : ℚ) := by
  rw [aeval_def, eval₂_at_intCast, eq_intCast, Int.cast_id]

theorem evalEqAdd {n : ℕ} (G : FlipCondition n ℤ[X]) (LatticeSubmoduleCondition : ℤ) (hG : ∀ i j, (G i j).coeff 0 = if i = j then LatticeSubmoduleCondition else 0) (N w : ℤ)
    (q : ℤ[X]) (u' : ℤ) (hq : q.eval (LatticeSubmoduleCondition * N * w) = LatticeSubmoduleCondition * u') (hu : u' ≠ 0) (hQ : LatticeSubmoduleCondition ≠ 0) :
    ∃ H : FlipCondition n ℤ, (((q.eval (LatticeSubmoduleCondition * N * w) : ℤ) : ℚ))⁻¹ • G.map (aeval ((LatticeSubmoduleCondition * N * w : ℤ) : ℚ)) =
      (u' : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • isAlgebraicIff H) := by
  have k : ∀ i j, ∃ h : ℤ, (G i j).eval (LatticeSubmoduleCondition * N * w) = (if i = j then LatticeSubmoduleCondition else 0) + LatticeSubmoduleCondition * N * w * h := fun i j => by
    obtain ⟨h, e⟩ := sub_dvd_eval_sub (LatticeSubmoduleCondition * N * w) 0 (G i j)
    exact ⟨h, by rw [← hG, coeff_zero_eq_eval_zero, ← sub_eq_iff_eq_add', e, sub_zero]⟩
  choose H hH using k
  refine ⟨Matrix.of H, Matrix.ext fun i j => ?_⟩
  have q0 : (LatticeSubmoduleCondition : ℚ) ≠ 0 := Int.cast_ne_zero.2 hQ
  have u0 : (u' : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, isAlgebraicIff, Matrix.of_apply,
    aevalEqEval_18, hH, hq]
  split_ifs <;> push_cast <;> field_simp <;> ring


theorem canonicalHeightsEqCastRingHom {n l : ℕ} [Fact l.Prime] {c : ℤ} {X W : FlipCondition n ℚ} {Y : FlipCondition n ℤ} (h : (c : ℚ) • (X - W) = isAlgebraicIff Y) :
    (c : ℚ_[l]) • (E.canonicalHeights_3 X - E.canonicalHeights_3 W) = Y.map (Int.castRingHom ℚ_[l]) := Matrix.ext fun i j => by
  have := congrArg (fun r : ℚ => (r : ℚ_[l])) (congrFun (congrFun h i) j)
  simpa [E.canonicalHeights_3, isAlgebraicIff] using this

theorem canonicalHeightsEqOne {n l : ℕ} [Fact l.Prime] : (E.canonicalHeights_3 (1 : FlipCondition n ℚ) : FlipCondition n ℚ_[l]) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem logBound_230 : logBound_19 := by
  intro D
  have a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2 := SiegelModularVarieties.F.isAlgebraicFinrankBoundMap SiegelModularVarieties.F.cardinalInProof
  obtain ⟨c, submoduleInProof_688⟩ := existsNcardIsIntegral a2 (1 + D.n + D.n)
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, he2Impl⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨c + e1 + e2 * D.n, fun 𝔱 x B a f d gam_3 hT => ?_⟩
  set ι := Int.castRingHom ℂ
  set matrixInProof_985 := ad D.L ℤ a
  set castInProof_2 := matrixInProof_985.map ι
  have q1Impl : ad D.L ℚ (zeroLocusGt a) = isAlgebraicIff matrixInProof_985 := (GaloisActionOnPoints.CosAddSinAddTheory.algebraMapIdentity_2 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (zeroLocusGt a)).map (Rat.cast : ℚ → ℂ) = castInProof_2 := q1Impl ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := gam_3.1
  have H : AdelicGaloisAction.HdImpl D x (zeroLocusGt a) := by
    show ad D.L ℝ x *ᵥ isAdicCompleteIdeal (zeroLocusGt a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ isAdicCompleteIdeal (zeroLocusGt a) = 0) ?_ ?_ ?_ ?_ gam_3.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [mulVecDotProductEq, matrixIdentity_12, matrixIdentity_8, show ad D.L ℚ (zeroLocusGt a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [isAdicCompleteIdeal]
    · rw [valueEqZero, zero_mulVec]
    · intro y z _ _ hy hz; rw [addIdentity_2, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [matrixMapSmulEq, smul_mulVec, hy, smul_zero]
  have addEqEnd := @ex D x hx (zeroLocusGt a) H castInProof_2 hA
  have ex' : ∀ M1Impl M2 : FlipCondition D.n ℂ, (∀ μ ∈ submoduleAddSubmonoid castInProof_2, ∀ v, castInProof_2 *ᵥ v = μ • v → M1Impl *ᵥ v = M2 *ᵥ v) → M1Impl = M2 :=
    fun M1Impl M2 hh => addEqEnd fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, s3Impl⟩ := aevalIdentity_2 matrixInProof_985
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → castInProof_2 *ᵥ v = μ • v → ‖μ‖ ≤ B := fun μ v z e => by
    have t := spanBound_5 e (f.map ι)
    rw [← aevalIdentity_7, hT.mNePolynomial.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.mNePolynomial.2.2.2.2 μ (mem_rootSet.2 ⟨hT.mNePolynomial.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have hSb : ∀ μ ∈ submoduleAddSubmonoid castInProof_2, ‖μ‖ ≤ B := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨P, q, m, z₀, u⟩ := submoduleInProof_688 (submoduleAddSubmonoid castInProof_2) B s1 s2 fun μ hμ => ⟨(s3Impl μ hμ).1, hSb μ hμ, (s3Impl μ hμ).2⟩
  obtain ⟨hNatDegreeLeN, hPc, hqs, hm0, hz₀, hq0Impl, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ submoduleAddSubmonoid castInProof_2, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [evalRingHomEqEval, Int.cast_natCast, ← u.zero (.inl rfl), sub_eq_zero]
    exact ⟨fun t => u.inj hμ (.inl rfl) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, kInProof, hMulEqOne_2, phiInProof_4, boundedDegree_142⟩ := castRingHomBound matrixInProof_985 (submoduleAddSubmonoid castInProof_2) s1 ex' _ hy0
  obtain ⟨C1, hDvdMulOfDvdLeft_3⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := hDvdMulOfDvdLeft_3 ▸ evalNormNatCast hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => hDvdMulOfDvdLeft_3 ▸ evalNormNatCast (hPc k).1 (hPc k).2 hz₀
  have distInProof_13 : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans hNatDegreeLeN) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨Bd, hEval_8⟩ : ∃ Bd : ℕ, Bd = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have hDvdMulOfDvdLeft : 0 < C1 := by rw [hDvdMulOfDvdLeft_3]; positivity
  have hDvdMulOfDvdLeft_2 : 0 < Bd := by rw [hEval_8]; positivity
  have hLeTransIdentity_4 : ρ.natAbs ≤ Bd ^ D.n := by
    have t := boundedDegree_142 Bd (by exact_mod_cast hDvdMulOfDvdLeft_2) fun μ hμ => (castRingHomLePow distInProof_13 hyc (hSb μ hμ)).trans_eq (by rw [hEval_8]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (Bd : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero hq0Impl hqz) kInProof), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have b2Impl : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have hcomapImpl : C1 ≤ (B + 2) ^ e1 := by
      rw [hDvdMulOfDvdLeft_3, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (kLePow _ _) le_rfl) (Nat.pow_le_pow_left (kLePow _ _) _)
    have hBd : Bd ≤ (B + 2) ^ e2 := by
      calc Bd = (c + 1) * (2 * C1) * (B + 1) ^ c := hEval_8
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (kLePow _ _) (Nat.mul_le_mul (by rw [pow_one]; exact b2Impl) hcomapImpl)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [he2Impl, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans hcomapImpl)) (hLeTransIdentity_4.trans (Nat.pow_le_pow_left hBd _))
      _ = _ := by rw [pow_add, pow_add, pow_mul]
  · intro l _ N hl hN hNl
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have hEvalNeHl_2 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have hEvalNeHl : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have finiteIndexInProof_15 : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have hPrimeIdentity_3 : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 hNl)
    have fN : (N : ZMod l) ≠ 0 := fun h => hPrimeIdentity_3 ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have hEvalDistinct_7 : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ hEvalNeHl
    have hEvalNeMapZero_2 : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => hEvalDistinct_7 (by rw [h, map_zero])
    obtain ⟨kkImpl, hkkImpl⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have hLogBound_46 : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * kkImpl) := by linear_combination hkkImpl
    have hu0 : (1 + N * w * kkImpl : ℤ) ≠ 0 := fun h => hEvalNeMapZero_2 (by rw [hLogBound_46, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [aevalEqEval_18]; exact Int.cast_ne_zero.2 hEvalNeMapZero_2
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have mvPolynomialInProof : aeval (0 : ℂ) (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(aevalIdentity_50 P q _ 0).1, u.zero (.inl rfl), ← (aevalIdentity_50 P q _ 0).2, inv_mul_cancel₀ n']
    obtain ⟨Is, inv, fix⟩ := topEqAlg hx H hA mvPolynomialInProof fun μ m ν m' hl2Impl => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' hl2Impl)
      rw [eval_mul, eval_mul, ← (aevalIdentity_50 P q _ 0).2] at this
      rw [(aevalIdentity_50 P q _ _).1, (aevalIdentity_50 P q _ _).1, (aevalIdentity_50 P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    set s := aeval (ad D.L ℚ (zeroLocusGt a)) (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have hJImpl : ∀ (A' : FlipCondition D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, castInProof_2 *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ submoduleAddSubmonoid castInProof_2, -μ ∈ submoduleAddSubmonoid castInProof_2 → sg μ ∈ submoduleAddSubmonoid castInProof_2) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg e1' e2' i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (addEqEnd (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : FlipCondition D.n ℤ)).map ι) fun μ m m' v k => (aevalEqCoeff_2 P 0 (e1' μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.supportMemIdeal _ (e2' μ m m')).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have submonoidInProof := hJImpl matrixInProof_985 id (fun μ v k => k) fun μ m _ => m
    have G2 := hJImpl (-matrixInProof_985) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, expInProof_149⟩ := evalEqAdd _ _ submonoidInProof N w q _ hLogBound_46 hu0 hq0Impl
    obtain ⟨H2, hH2⟩ := evalEqAdd _ _ G2 N w q _ hLogBound_46 hu0 hq0Impl
    have hs : s = ((1 + N * w * kkImpl : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • isAlgebraicIff H1) := by
      rw [← expInProof_149, ← aevalEqEval_18, ← aevalIdentity_25, ← q1Impl]
    have hs' : aeval (-ad D.L ℚ (zeroLocusGt a)) (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * kkImpl : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • isAlgebraicIff H2) := by
      rw [← hH2, ← aevalEqEval_18, ← aevalIdentity_25, q1Impl, isAlgebraicIff, isAlgebraicIff, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (matrixInProof_985.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (zeroLocusGt a)) _ = _
      rw [q1Impl]; exact aevalIdentity_25 P q _ matrixInProof_985
    generalize hu : (1 + N * w * kkImpl : ℤ) = u at hs hs' hLogBound_46 hu0
    obtain ⟨ε, hSubMemPow, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have hAlgebraMapBound_10 : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, hSubMemPow, Int.cast_mul]
    have submoduleEqM : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (zeroLocusGt a)) (polynomialInProof P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - kkImpl • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hEvalDistinct_7 ?_)
        rw [hLogBound_46, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) kkImpl)
          rwa [show u - ↑N * w * kkImpl = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [isAlgebraicIff, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hAlgebraMapBound_10]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [isAlgebraicIff, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hAlgebraMapBound_10]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [isAlgebraicIff, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, hAlgebraMapBound_10]
      have hu' : (u : ℚ) = 1 + N * w * kkImpl := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro nodeInProof _
      set SubalgebraAddBoundMatrixIdentityData := aeval matrixInProof_985 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set IsIntegralSubgroupCondition := aeval matrixInProof_985 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set MvPolynomialCarrier_3 : FlipCondition D.n ℚ := 1 - (ρ : ℚ)⁻¹ • isAlgebraicIff (V * SubalgebraAddBoundMatrixIdentityData)
      have idealQuotient_21 : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 kInProof
      have hMulEqMatrix_7 : ∀ A X : FlipCondition D.n ℤ, isAlgebraicIff A * isAlgebraicIff X = isAlgebraicIff (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have setInProof_2 : isAlgebraicIff matrixInProof_985 * MvPolynomialCarrier_3 = 0 := by
        have e : MvPolynomialCarrier_3 = (ρ : ℚ)⁻¹ • isAlgebraicIff (ρ • 1 - V * SubalgebraAddBoundMatrixIdentityData) := Matrix.ext fun i j => by
          simp only [MvPolynomialCarrier_3, isAlgebraicIff, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, hMulEqMatrix_7, phiInProof_4]
        ext i j; simp [isAlgebraicIff]
      have hcol : ∀ j, ad D.L ℚ (zeroLocusGt a) *ᵥ (fun k => MvPolynomialCarrier_3 k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun setInProof_2 i) j
        rw [q1Impl]; simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hsP : s * MvPolynomialCarrier_3 = MvPolynomialCarrier_3 := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hmem : (E.canonicalHeights_3 MvPolynomialCarrier_3 : FlipCondition D.n ℚ_[l]) *ᵥ nodeInProof ∈ flipCondition l 𝔱 := by
        have e : (E.canonicalHeights_3 MvPolynomialCarrier_3 : FlipCondition D.n ℚ_[l]) *ᵥ nodeInProof = ∑ j, nodeInProof j • SpecialClosureComplexity.submoduleMatrixProjectiveVarieties (fun k => MvPolynomialCarrier_3 k j) := funext fun i => by
          simp [mulVec, dotProduct, E.canonicalHeights_3, SpecialClosureComplexity.submoduleMatrixProjectiveVarieties, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have hMem_26 : isAlgebraicIff IsIntegralSubgroupCondition = (aeval (matrixInProof_985.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have e1' := aevalIdentity_7 (evalRingHom (q.eval 0 * N * w)) (matrixInProof_985.map C) P
        rw [show (matrixInProof_985.map C).map (evalRingHom (q.eval 0 * N * w)) = matrixInProof_985 from Matrix.ext fun i j => by simp] at e1'
        ext i j
        simp only [IsIntegralSubgroupCondition, map_sub, aeval_C, ← e1', Algebra.algebraMap_eq_smul_one, isAlgebraicIff, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, aevalEqEval_18, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have hSqImpl : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s - 1) = isAlgebraicIff IsIntegralSubgroupCondition := by
        rw [hMem_26, hs0, aevalEqEval_18, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 hEvalNeMapZero_2), one_smul]
      have hS := canonicalHeightsEqCastRingHom (l := l) hSqImpl
      rw [canonicalHeightsEqOne] at hS
      have realInProof_31 : ((ρ : ℤ) : ℚ) • (1 - MvPolynomialCarrier_3) = isAlgebraicIff (V * SubalgebraAddBoundMatrixIdentityData) := by
        simp only [MvPolynomialCarrier_3, sub_sub_cancel, smul_smul, mul_inv_cancel₀ idealQuotient_21, one_smul]
      have hP := canonicalHeightsEqCastRingHom (l := l) realInProof_31
      rw [canonicalHeightsEqOne] at hP
      have hK : V * IsIntegralSubgroupCondition * (V * SubalgebraAddBoundMatrixIdentityData) = (ρ • 1 + V * (IsIntegralSubgroupCondition - SubalgebraAddBoundMatrixIdentityData)) * (V * SubalgebraAddBoundMatrixIdentityData) := by
        calc V * IsIntegralSubgroupCondition * (V * SubalgebraAddBoundMatrixIdentityData) = V * SubalgebraAddBoundMatrixIdentityData * (V * SubalgebraAddBoundMatrixIdentityData) + V * (IsIntegralSubgroupCondition - SubalgebraAddBoundMatrixIdentityData) * (V * SubalgebraAddBoundMatrixIdentityData) := by noncomm_ring
          _ = _ := by rw [hMulEqOne_2, add_mul, smul_mul, one_mul]
      have complexInProof_15 : IsIntegralSubgroupCondition.map φ = SubalgebraAddBoundMatrixIdentityData.map φ := by
        simp only [IsIntegralSubgroupCondition, SubalgebraAddBoundMatrixIdentityData]
        rw [aevalIdentity_7, aevalIdentity_7, evalRingHomEqEval_2, evalRingHomEqEval_2, hφt]
      have hExpBound_11 : φ.mapMatrix (ρ • 1 + V * (IsIntegralSubgroupCondition - SubalgebraAddBoundMatrixIdentityData)) = φ ρ • (1 : FlipCondition D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ IsIntegralSubgroupCondition, RingHom.mapMatrix_apply φ SubalgebraAddBoundMatrixIdentityData, complexInProof_15, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have hdetImpl : ¬ (l : ℤ) ∣ (ρ • 1 + V * (IsIntegralSubgroupCondition - SubalgebraAddBoundMatrixIdentityData)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, hExpBound_11, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ finiteIndexInProof_15 e
      have hSP : (E.canonicalHeights_3 s : FlipCondition D.n ℚ_[l]) * E.canonicalHeights_3 MvPolynomialCarrier_3 = E.canonicalHeights_3 MvPolynomialCarrier_3 :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.canonicalHeights_3 MvPolynomialCarrier_3 *ᵥ nodeInProof, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact normBoundInProof_47 _ _ _ V IsIntegralSubgroupCondition (V * SubalgebraAddBoundMatrixIdentityData) _ ρ hEvalNeMapZero_2 kInProof hS hP hK hdetImpl hSP nodeInProof
end

end PureShimura.GaloisRepresentations
