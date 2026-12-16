import P.PointedCurveHeights.RootDifferenceHeights.RothCondition

noncomputable section

namespace Arithmetic.MilnorWood.CoversAndRothBounds

open NumberField Height Module Polynomial

namespace discrHsize

theorem algebraicClosureEqProd (f : ℤ[X]) (d : ℕ) (hf : f.natDegree = d) :
    ∃ α : Fin d → ℂ, AlgebraMapLeadingCoeffCondition f α := by
  have hinj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  set p := f.map (algebraMap ℤ ℂ) with hSpanIdentity
  have hcard : Multiset.card p.roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hSpanIdentity, natDegree_map_eq_of_injective hinj, hf]
  have hp : C p.leadingCoeff * (p.roots.map fun a => X - C a).prod = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  set l := p.roots.toList with starInProof_9
  have hl : l.length = d := by rw [starInProof_9, Multiset.length_toList, hcard]
  subst hl
  clear_value l
  have hroots : p.roots = (l : Multiset ℂ) := by rw [starInProof_9, Multiset.coe_toList]
  refine ⟨fun i => l[(i : ℕ)], ?_⟩
  unfold AlgebraMapLeadingCoeffCondition
  rw [← leadingCoeff_map_of_injective hinj]
  show p = C p.leadingCoeff * ∏ i : Fin l.length, (X - C l[(i : ℕ)])
  conv_lhs => rw [← hp]
  congr 1
  rw [hroots, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_getElem]
  exact Fintype.prod_equiv (finCongr (List.length_map _)) _ _ fun i => by simp

end discrHsize

open discrHsize in
theorem discrHsize : UniformConditionCondition_2 := by
  intro discr hsize transform generatorInProof_4 generatorInProof_3 d hd ε hε
  obtain ⟨cs, hcs1, hcs⟩ := hsize.2 d
  obtain ⟨cc, hcc0, hcc⟩ := generatorInProof_4 d (by omega)
  obtain ⟨AnalyticOnNhdMetricCondition, hBD⟩ := generatorInProof_3 d ε hε
  refine ⟨cc * cs ^ (d - 2) * AnalyticOnNhdMetricCondition, ?_⟩
  intro f hf hD x y V hxy hV hV0
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  obtain ⟨α, hα⟩ := algebraicClosureEqProd f d hf
  obtain ⟨hMvPolynomial_6, g, β, hg, hgl, hDiscrEqOne, hβ, hPowEqLeSelfPow_11⟩ := transform f d x y V α hf hα hxy hV hV0
  have hNeInProof : ∀ i, (x : ℂ) - α i * y ≠ 0 := by
    intro i h
    apply hV0
    have : (V : ℂ) = 0 := by
      rw [hMvPolynomial_6, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero]
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ := hcc α x y hNeInProof
  obtain ⟨-, hdisc⟩ := discr ℤ ℂ f d α rEqZero hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ with hPdef
  have hsq : √|(f.discr : ℝ)| = |(f.leadingCoeff : ℝ)| ^ (d - 1) * P := by
    have h1 : |(f.discr : ℝ)| = (|(f.leadingCoeff : ℝ)| ^ (d - 1) * P) ^ 2 := by
      have := congrArg norm hdisc
      simp only [algebraMap_int_eq, eq_intCast, norm_mul, norm_pow, Complex.norm_intCast,
        norm_prod] at this
      rw [this, mul_pow, ← pow_mul, show 2 * d - 2 = (d - 1) * 2 by omega, hPdef]
      simp_rw [Finset.prod_pow]
    rw [h1, Real.sqrt_sq (by positivity)]
  obtain ⟨hs1, -, -, -, hM, -⟩ := hcs f rEqZero hf
  have hM' := hM α hα
  have hDiscrDistinct_2 : g.discr ≠ 0 := hDiscrEqOne ▸ hD
  have hdiam := (hBD g hg hDiscrDistinct_2 (β a) (hβ a) (β b) (hβ b)).2
  rw [hgl, hDiscrEqOne] at hdiam
  rw [← hPowEqLeSelfPow_11 a b, Complex.norm_intCast, Complex.norm_intCast] at hab
  have hVn : |(V : ℝ)| = |(f.leadingCoeff : ℝ)| * ∏ i, ‖(x : ℂ) - α i * y‖ := by
    have := congrArg norm hMvPolynomial_6
    rwa [norm_mul, norm_prod, Complex.norm_intCast, Complex.norm_intCast] at this
  set s := √|(f.discr : ℝ)| with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast hD))
  have hminImpl : min |(f.discr : ℝ)| (idealMembership f.discr * s) = s * min (idealMembership f.discr) s := by
    rw [← Real.mul_self_sqrt (abs_nonneg (f.discr : ℝ)), ← hsdef, mul_comm s (min _ _),
      min_mul_of_nonneg _ _ hs0.le, min_comm, mul_comm (idealMembership _) s]
  rw [hminImpl] at hdiam
  set A := |(f.leadingCoeff : ℝ)|
  set H := max |(x : ℝ)| |(y : ℝ)|
  set submoduleInProof_31 := ∏ i, max 1 ‖α i‖
  set Lp := ∏ i, ‖(x : ℂ) - α i * y‖
  set BtImpl := ‖β a - β b‖
  have hA : 0 ≤ A := abs_nonneg _
  have hMp : 0 ≤ submoduleInProof_31 := Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
  have hd1Impl : d - 1 = (d - 2) + 1 := by omega
  have key : s * H ^ (d - 2) ≤ s * (cc * cs ^ (d - 2) * AnalyticOnNhdMetricCondition * idealMembership V * min (idealMembership f.discr) s *
      MilnorWood.size f ^ (d - 2) * idealMembership (V * f.discr) ^ ε) := by
    calc s * H ^ (d - 2) = A ^ (d - 1) * (H ^ (d - 2) * P) := by rw [hsq]; ring
      _ ≤ A ^ (d - 1) * (cc * submoduleInProof_31 ^ (d - 2) * Lp * BtImpl) := by gcongr
      _ = cc * (A * submoduleInProof_31) ^ (d - 2) * ((A * Lp) * BtImpl) := by rw [hd1Impl]; ring
      _ ≤ cc * (cs * MilnorWood.size f) ^ (d - 2) * (|(V : ℝ)| * BtImpl) := by
          rw [← hVn]; gcongr
      _ ≤ cc * (cs * MilnorWood.size f) ^ (d - 2) *
          (AnalyticOnNhdMetricCondition * idealMembership V * (s * min (idealMembership f.discr) s) * idealMembership (V * f.discr) ^ ε) := by
          gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hs0

end Arithmetic.MilnorWood.CoversAndRothBounds
