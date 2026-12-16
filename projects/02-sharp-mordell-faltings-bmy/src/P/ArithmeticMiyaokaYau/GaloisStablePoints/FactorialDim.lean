import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.GaloisStablePoints.MulGt

noncomputable section

namespace Arithmetic.Parshin.SlopeInequality.SubResPrimesWordData

open Module FunctionFieldCurves NumberField DynamicalSetting PluricanonicalDegree ConeFintypeDecEqLabelData EffectiveFormImpl
open scoped Classical

theorem factorialDim_2 (G : ConeFintypeDecEqLabelData.DomIntegralIdentityFinFaceData) : LamFrameCondition_2 := by
  refine ⟨fun p => (((33 * p.2 ^ 2).factorial ^ (33 * p.2 ^ 2 + 1)) ^ 3 * p.2.factorial ^ (p.2 ^ 2 * 32 + 1)) ^ dim p.1 32,
    by unfold dim; fun_prop, fun g N₀ => ?_⟩
  have fl := applyNatCastLeOne G.val G.valInProof_5 (mvPolynomialInProof_168 G.aevalEqAlgebraMap G.val G.valInProof_3.eq valCondition)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (33 * N₀ ^ 2).factorial ^ (33 * N₀ ^ 2 + 1) := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c : ℕ, c = N₀.factorial ^ (N₀ ^ 2 * 32 + 1) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hc ▸ pow_ne_zero _ (Nat.factorial_ne_zero _)
  have hValueNonneg_32 : c' ≠ 0 := hc' ▸ pow_ne_zero _ (Nat.factorial_ne_zero _)
  refine ⟨(c ^ 3 * c') ^ dim g 32, by rw [hc, hc'], by positivity, fun F K _ _ _ _ _ _ n C X s b v y hP hvImpl hS a ha => ?_⟩
  have hN := Nat.le_self_pow two_ne_zero N₀
  have one : ∀ (w : ℕ) φ, 0 < w → w ≤ 32 → φ ∈ X.R w 0 ∧ Pt v X b (33 * N₀ ^ 2) w φ → (c : AlgebraicClosureCarrier) • φ ∈ X.R w 0 ∧
      ∀ V : ValuationSubring K, AlgebraMapIntermediateFieldCondition V v → ∃ d ∈ V, ∃ u ∈ Finset.univ.image fun i => X.x - algebraMap AlgebraicClosureCarrier K (b i),
        (c : AlgebraicClosureCarrier) • φ = d * (X.D u / u) ^ w := fun w φ h0 h1 h => ⟨Submodule.smul_mem _ _ h.1, fun V hV => by
    obtain ⟨i, hi⟩ := fl N₀ _ w K X s b hP.branch hP.le (by nlinarith) h0 v hvImpl φ h.1 h.2 V hV
    have hD : X.D (X.x - algebraMap AlgebraicClosureCarrier K (b i)) = 1 := by rw [map_sub, X.hD, X.D.map_algebraMap, sub_zero]
    have hu : X.x - algebraMap AlgebraicClosureCarrier K (b i) ≠ 0 := fun e => by simp [e] at hD
    refine ⟨_, hi, _, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [hD, mul_assoc, ← mul_pow, mul_one_div_cancel hu, one_pow, mul_one, Algebra.smul_def, map_natCast, hc]
    push_cast
    rfl⟩
  obtain ⟨e, γ, he, hγ, hy⟩ := hS (fun i => (c : AlgebraicClosureCarrier) • a i) _ fun i => ⟨one 7 _ (by omega) (by omega) (ha i).1,
    one 7 _ (by omega) (by omega) (ha i).2.1, one 17 _ (by omega) (by omega) (ha i).2.2⟩
  have q0 : (c : AlgebraicClosureCarrier) ≠ 0 := Nat.cast_ne_zero.2 c0
  have p0 := v.pos q0
  have p1 : 0 < v c' := v.pos (Nat.cast_ne_zero.2 hValueNonneg_32)
  have hw : (fun i => pderivDivisibility X (a i)) = fun i => ∑ j, (((c : AlgebraicClosureCarrier) ^ 3)⁻¹ • γ) i j • e j := funext fun i => by
    simp only [Matrix.smul_apply, smul_assoc, ← Finset.smul_sum, ← hγ]
    rw [eq_inv_smul_iff₀ (pow_ne_zero 3 q0)]
    simp only [pderivDivisibility, Prod.smul_fst, Prod.smul_snd, Derivation.map_smul]
    simp only [Algebra.smul_def, map_pow]
    ring
  refine placeLeC (Real.exp_pos _).le one_pos.le fun Q hQ => ?_
  have h := (G.placeInProof_5 K X s b hP.branch v 32 _ e 1 (v c')⁻¹ (by omega) (by positivity) (fun j => (he j).1)
    (fun i Q hQ ρ hρ hb => by
      have h := G.valInProof_3.fin K X s b hP.branch v N₀ 32 hvImpl (le_self_add.trans hP.le) _ (he i).1 (he i).2 Q hQ ρ hρ hb
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rwa [← one_div, le_div_iff₀' p1, hc', Nat.cast_pow, map_pow]) Q hQ).2 hvImpl
  rw [Matrix.det_one, map_one, one_mul] at h
  rw [hw, sumEqDet G.aevalEqAlgebraMap G.valInProof_3.eq hP.branch v (w := 32) (by omega) (fun j => (he j).1) _ hQ, Matrix.det_smul, Real.exp_add,
    Real.exp_log (v.pos (Nat.cast_ne_zero.2 (by positivity)))]
  simp only [Nat.cast_pow, Nat.cast_mul, map_mul, map_pow, map_inv₀, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)).trans
    (hy.trans_eq' ?_)
  rw [mul_pow, inv_pow, inv_pow]
  field_simp

end Arithmetic.Parshin.SlopeInequality.SubResPrimesWordData

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.ConeFintypeDecEqLabelData

theorem factorialDim : LocCondition_2 := SlopeInequality.SubResPrimesWordData.factorialDim_2

end Arithmetic.EffectiveFormImpl
