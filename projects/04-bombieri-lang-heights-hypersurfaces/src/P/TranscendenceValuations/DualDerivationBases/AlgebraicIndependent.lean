import P.TranscendenceValuations.DualDerivationBases.UncurryL
import P.TranscendenceValuations.UltraproductPlaces.Tower
set_option autoImplicit false

namespace UniformBoundedness.OverValuationCondition_3
open Polynomial IntermediateField ValuationHeightToolkit
noncomputable section

theorem algebraicIndependent : ValueGroupValuationSubringCondition := fun k L _ _ _ _ _ n D y c g A l s A0Impl reg O o oneLtValuation => by_contra fun supportLeLog => by
  have top : ∀ a, a ∈ intermediateFieldInProof_12 k y (n + 1) := fun a => by
    rw [intermediateFieldIffIsAlgebraic_2, show y '' {i | i.1 < n + 1} = Set.range y by ext; simp [Fin.is_le]]
    exact c.tb.isAlgebraic_field.isAlgebraic a
  have pa : ∀ z : Fin (n + 1) → L, degreeOfEqMinpoly z (n + 1) = ∏ i, z i := fun z => by simp [degreeOfEqMinpoly, Fin.is_le]
  have instMaxInProof_2 : ∀ (i : Fin (n + 1)) (z : L), y i - z ∈ intermediateFieldInProof_12 k y i → z ≠ 0 := fun i z a b => transcendentalIntermediateField c.tb.1 i
    (isAlgebraic_algebraMap (⟨_, by simpa [b] using a⟩ : intermediateFieldInProof_12 k y i))
  replace supportLeLog : ∀ z : Fin (n + 1) → L, (∀ i : Fin (n + 1), y i - z i ∈ intermediateFieldInProof_12 k y i) → ∀ i, O.valuation (s i) ≤ O.valuation (g * ∏ j, z j) ^ A :=
    fun z b i => (Finset.le_sup (f := fun i => O.valuation (s i)) (Finset.mem_univ i)).trans
      (not_lt.1 fun e => supportLeLog ⟨z, fun j => ⟨instMaxInProof_2 j _ (b j), intermediateFieldIffIsAlgebraic_2.1 (b j)⟩, e⟩)
  choose H hH using fun i => IsAlgClosed.exists_pow_nat_eq (s i) A0Impl
  have g0Impl : ∀ i, g * (H i / g) = H i := fun i => (eq_or_ne g 0).elim (fun z => by
    have : s i = 0 := by simpa [z, A0Impl.ne'] using supportLeLog y (by simp) i
    rw [z, zero_mul, (pow_eq_zero_iff A0Impl.ne').1 ((hH i).trans this)]) (mul_div_cancel₀ _)
  obtain ⟨W, z, a, i₀, o', -, b, i2Impl, valuationLtIsAlgebraic, e⟩ := towerImpl c.tb.1 (n + 1) le_rfl O o 
    (by_contra fun u => oneLtValuation (eq_top_iff.2 fun a _ => by_contra fun m => u ⟨a, top a, m⟩)) l (fun i => H i / g) (fun _ => top _) fun z b i => by
      have := supportLeLog z b i
      rw [← hH, map_pow, pow_le_pow_iff_left₀ zero_le' zero_le' A0Impl.ne', map_mul] at this
      rw [pa, map_div₀]
      exact div_le_of_le_mul₀ zero_le' zero_le' (this.trans_eq (mul_comm _ _))
  have finsuppStrictBound : ∀ i, z i / a i ≠ 0 := fun i => div_ne_zero (instMaxInProof_2 i _ (b i).1) (b i).2.2
  obtain ⟨ε, e1, e2, e3Impl⟩ : ∃ ε : Fin (n + 1) → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ i, i ≠ i₀ → ε i = 1) ∧
      W.valuation ((z i₀ / a i₀) ^ ε i₀) < 1 := by
    rcases not_and_or.1 i2Impl with u | u <;> replace u := (div_lt_one₀ (zero_le'.trans_lt (not_le.1 u))).2 (not_le.1 u)
    · exact ⟨Function.update 1 i₀ (-1), fun i => by by_cases r : i = i₀ <;> simp [r], fun i r => by simp [r], by
        rwa [Function.update_self, zpow_neg_one, inv_div, map_div₀]⟩
    · exact ⟨1, fun _ => .inl rfl, fun _ _ => rfl, by rwa [Pi.one_apply, zpow_one, map_div₀]⟩
  have kill : ∀ (i : Fin (n + 1)), ∀ x ∈ intermediateFieldInProof_12 k y i, D i x = 0 := fun i x m => (Submodule.mem_bot _).1 (supportedMembership_2 (D i) _ ⊤
    (fun _ _ => mem_top) ⊥ (Set.forall_mem_image.2 fun j r => (Submodule.mem_bot _).2 ((c.dual i j).trans (if_neg (Fin.ne_of_gt r))))
      mem_top (intermediateFieldIffIsAlgebraic_2.1 m))
  have mm : ∀ i j : Fin (n + 1), i < j → z i / a i ∈ intermediateFieldInProof_12 k y j := fun i j r => div_mem (zMemIntermediateField r (b i).1) (intermediateFieldBound_7 r.le (b i).2.1)
  obtain ⟨π, p0, p1⟩ : ∃ π : Equiv.Perm (Fin (n + 1)), π 0 = i₀ ∧ ∀ i : Fin n, π i.succ = i₀.succAbove i.rev :=
    ⟨((finSuccEquiv n).trans Fin.revPerm.optionCongr).trans (finSuccEquiv' i₀).symm, by simp, by simp⟩
  have valuationLtIsAlgebraic := fun i : Fin n => valuationLtIsAlgebraic _ (i₀.succAbove i.rev).2 (i₀.succAbove_ne _)
  have jac : W.valuation (aevalInProof_3 D fun i => (z (π i) / a (π i)) ^ ε (π i)) * W.valuation (∏ i, z i) = 1 := by
    obtain ⟨M, hM⟩ : ∃ M : Matrix _ _ L, M = .of fun r i => D r ((z i / a i) ^ ε i) / (z i / a i) ^ ε i := ⟨_, rfl⟩
    have t : M.BlockTriangular id := fun r i u => by rw [hM, Matrix.of_apply, kill r _ (zpow_mem (mm i r u) _), zero_div]
    have u : ∀ i, W.valuation (M i i * z i) = 1 := fun i => by
      have d := kill i _ (b i).1
      rw [map_sub, c.dual, if_pos rfl, sub_eq_zero] at d
      have := instMaxInProof_2 i _ (b i).1
      have := (b i).2.2
      have := zpow_ne_zero (ε i) (finsuppStrictBound i)
      have : M i i * z i = ε i := by
        rw [hM, Matrix.of_apply, Derivation.leibniz_zpow, Derivation.leibniz_div_const _ _ _ (kill i _ (b i).2.1), ← d,
          zpow_sub_one₀ (finsuppStrictBound i), smul_eq_mul, smul_eq_mul, zsmul_eq_mul]
        generalize (z i / a i) ^ ε i = w at *
        field_simp
      rcases e1 i with u | u <;> simp [this, u, -map_mul]
    rw [show (aevalInProof_3 D fun i => (z (π i) / a (π i)) ^ ε (π i)) = (M.submatrix id π).det from hM ▸ rfl, Matrix.det_permute',
      Matrix.det_of_upperTriangular t, map_mul, mul_assoc, ← map_mul W.valuation (∏ i, M i i), ← Finset.prod_mul_distrib, map_prod,
      Finset.prod_eq_one fun i _ => u i]
    rcases Int.units_eq_one_or π.sign with u | u <;> simp [u]
  have e4 : ∀ i, ε (i₀.succAbove i) = 1 := fun i => e2 _ (i₀.succAbove_ne i)
  refine (reg W (fun i => (z (π i) / a (π i)) ^ ε (π i)) ⟨o', zpow_ne_zero _ (finsuppStrictBound _), by simpa only [p0] using e3Impl, fun P r => ?_⟩).not_ge ?_
  · simp only [p1, e4, zpow_one]
    refine le_antisymm ?_ (pEqZero o' _ (fun i => intermediateFieldInProof_12 k y (i₀.succAbove i.rev)) (fun i => ⟨valuationLtIsAlgebraic i, fun j u =>
      mm _ _ (Fin.succAbove_lt_succAbove_iff.2 (Fin.rev_lt_rev.2 u))⟩) P r)
    exact ((Over.isPrimeLeValuation o' fun i => (W.valuation_le_one_iff _).1 (valuationLtIsAlgebraic i).1).choose_spec.2 P).1
  refine (mul_le_mul_right (Finset.sup_le fun i _ => ?_ : valueGroupInProof W s ≤ (W.valuation (∏ i, z i) * W.valuation g) ^ A) _).trans_eq
    (by rw [← mul_pow, ← mul_assoc, jac, one_mul])
  rw [← hH, ← g0Impl, map_pow, map_mul, mul_comm, ← pa]
  exact pow_le_pow_left' (mul_le_mul_left (e i) _) _

end
end UniformBoundedness.OverValuationCondition_3
