import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem charZeroCharZeroOfInjectiveAlgebra_34 : ArithmeticValuationCondition_5 := by
  intro cl hK hD hL k F _ _ _ hc X σ R e e' i hσ s hs
  have := hc.charZeroInProof
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hloc := (hK k F X).1
  have hz := R.evalIdentity_6 cl.ratFunc_3
  have hz0Impl := R.aevalIffNeZero cl.ratFunc_3
  set z := R.aevalIff_4
  have h0 := (X.valuationIdentityDistinct cl.ratFunc cl.frameCondition cl.derivationCondition cl.ratFunc_9 R hz).1
  obtain ⟨hvImpl, -⟩ := hL k F X.D (X.D z)⁻¹ (z ^ (-e)) (z ^ (-e')) i s hs.2
  have hδ : ((X.D z)⁻¹ • X.D) z = 1 := by simp [h0]
  generalize (X.D z)⁻¹ • X.D = δ at hvImpl hδ
  have up : ∀ n f, R.oneLeFinrank n f → R.oneLeFinrank n (σ f) := fun n f h => h.imp (fun h => by simp [h]) fun h => by rwa [hσ]
  have down : ∀ (j : ℕ) n f, R.oneLeFinrank n f → R.oneLeFinrank (n - j) (δ^[j] f) := fun j n f h => by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have := ((hD k F X R z hz).1 0 _ (derivationRestrictScalars δ)).1 0 (by norm_num)
        (Or.inr (by simp [hδ, R.valuationIdentityIffExp cl.unfoldVAdd])) _ _ ih
      exact R.leTransInProof (by push_cast; omega) this
  have hε : ∀ j : ℕ, R.oneLeFinrank j ((σ z - z) ^ j) := fun j => by
    induction j with
    | zero => exact Or.inr (by simp [R.valuationIdentityIffExp cl.unfoldVAdd])
    | succ j ih =>
      rw [pow_succ]
      exact R.algebraMapInProof_3 cl.unfoldVAdd ih (R.subEqAddNeg cl.unfoldVAdd cl.addValuationWithTop (up _ _ (Or.inr hz.ge)) (Or.inr hz.ge))
  let π := Algebra.TensorProduct.productMap (AlgHom.id k F) σ
  let T : F ⊗[k] F →ₗ[k] F := π.toLinearMap -
    ∑ j ∈ Finset.range i, ((j.factorial : k)⁻¹) • LinearMap.mulRight k ((σ z - z) ^ j) ∘ₗ idealIdentity δ j
  have hT : ∀ s, T s = π s - ∑ j ∈ Finset.range i, algebraMap k F (j.factorial : k)⁻¹ * (idealIdentity δ j s * (σ z - z) ^ j) :=
    fun s => by simp [T, LinearMap.sum_apply, Algebra.smul_def]
  have coefficientNormInProof : ∀ u f, T (u ⊗ₜ f) = u * T (1 ⊗ₜ f) := fun u f => by
    simp only [hT, idealIdentityEqPow, π, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, mul_sub, Finset.mul_sum,
      one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have finrankEqSubmodule : ∀ m j : ℕ, δ^[j] (z ^ m) = m.descFactorial j * z ^ (m - j) := fun m j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Nat.descFactorial_succ, Derivation.leibniz, Derivation.leibniz_pow, hδ]
      simp [Nat.sub_sub]
      ring
  have mono : ∀ m < i, T (1 ⊗ₜ (z ^ m)) = 0 := fun m hm => by
    have e1 : π (1 ⊗ₜ (z ^ m)) = (σ z - z + z) ^ m := by simp [π]
    rw [hT, e1, add_pow, sub_eq_zero, Finset.sum_subset (Finset.range_subset_range.2 (by omega : m + 1 ≤ i))
      fun j _ hj => by simp [Nat.choose_eq_zero_of_lt (by simpa using hj : m < j)]]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (j.factorial : F) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    rw [idealIdentityEqPow, finrankEqSubmodule, Nat.descFactorial_eq_factorial_mul_choose, map_inv₀, map_natCast]
    push_cast
    field_simp
  have taylor : ∀ d m : ℕ, m + d = i → ∀ f, R.oneLeFinrank m f → R.oneLeFinrank i (T (1 ⊗ₜ f)) := by
    intro d
    induction d with
    | zero =>
      rintro m rfl f hf
      rw [hT]
      refine R.subEqAddNeg cl.unfoldVAdd cl.addValuationWithTop (by simpa [π] using up _ _ hf) (R.sumMembership cl.addValuationWithTop _ _ _ fun j _ => ?_)
      have := R.algebraMapInProof_3 cl.unfoldVAdd (R.algebraMapInProof_4 cl.ratFunc (j.factorial : k)⁻¹)
        (R.algebraMapInProof_3 cl.unfoldVAdd (down j _ _ hf) (hε j))
      rw [idealIdentityEqPow, one_mul]
      exact R.leTransInProof (by simp) this
    | succ d ih =>
      intro m hm f hf
      have hp : R.valuationIdentity (z ^ m) = m := by rw [R.orderIdentity_3 cl.unfoldVAdd hz0Impl, hz, mul_one]
      have h1 : R.oneLeFinrank 0 (f * (z ^ m)⁻¹) := by
        simpa using R.algebraMapInProof_3 cl.unfoldVAdd hf (Or.inr (by rw [R.orderIdentity cl.unfoldVAdd (pow_ne_zero _ hz0Impl), hp]) :
          R.oneLeFinrank (-m) (z ^ m)⁻¹)
      have h2 := R.algebraMapInProof_3 cl.unfoldVAdd (R.algebraMapInProof_11 cl h1) (Or.inr hp.ge)
      rw [sub_mul, inv_mul_cancel_right₀ (pow_ne_zero _ hz0Impl), ← Algebra.smul_def] at h2
      have := ih (m + 1) (by omega) _ (R.leTransInProof (by push_cast; omega) h2)
      rwa [tmul_sub, tmul_smul, map_sub, map_smul, mono m (by omega), smul_zero, sub_zero] at this
  have aevalMembership : ∀ n : ℤ, R.oneLeFinrank n (z ^ n) := fun n => Or.inr (by rw [R.valuationIdentityIdentity cl.unfoldVAdd hz0Impl, hz, mul_one])
  have h1 := submoduleISupInduction (p := fun s => R.oneLeFinrank i (T s))
    (fun u hu q hq => by
      rw [coefficientNormInProof]
      simpa using R.algebraMapInProof_3 cl.unfoldVAdd ((hloc _ _ _).1 hu) (taylor i 0 (by simp) q ((hloc _ _ _).1 hq)))
    (fun s s' h h' => by rw [map_add]; exact cl.addValuationWithTop k F R _ _ _ h h')
    (mulMemBox (W := detLog R 0) (W' := detLog R 0)
      (fun f hf => (hloc _ _ _).2 (by simpa using R.algebraMapInProof_3 cl.unfoldVAdd (aevalMembership (-e)) ((hloc _ _ _).1 hf)))
      (fun f hf => (hloc _ _ _).2 (by simpa using R.algebraMapInProof_3 cl.unfoldVAdd (aevalMembership (-e')) ((hloc _ _ _).1 hf))) hs.1 :
        (z ^ (-e)) ⊗ₜ[k] (z ^ (-e')) * s ∈ _)
  rw [hT, Finset.sum_eq_zero fun j hj => by rw [valuationBoundIffEval.1 hvImpl j (Finset.mem_range.1 hj), zero_mul, mul_zero],
    sub_zero] at h1
  have h2 := R.algebraMapInProof_3 cl.unfoldVAdd (R.algebraMapInProof_3 cl.unfoldVAdd (aevalMembership e) (up _ _ (aevalMembership e'))) h1
  have e2 : z ^ e * σ (z ^ e') = π ((z ^ e) ⊗ₜ (z ^ e')) := rfl
  rwa [e2, ← map_mul, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, ← zpow_add₀ hz0Impl, ← zpow_add₀ hz0Impl,
    add_neg_cancel, add_neg_cancel, zpow_zero, ← Algebra.TensorProduct.one_def, one_mul] at h2

end Arithmetic.FunctionFieldCurves.SlopeInequality
