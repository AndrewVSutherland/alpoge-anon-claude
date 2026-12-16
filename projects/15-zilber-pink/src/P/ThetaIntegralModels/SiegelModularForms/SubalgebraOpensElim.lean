module
public import P.ThetaIntegralModels.SiegelModularForms.PNeTotalDegree
public import P.ThetaIntegralModels.SiegelModularForms.Frame
public import P.ThetaIntegralModels.SiegelModularForms.FactorialSubalgebraOpens
public import P.ThetaIntegralModels.SiegelModularForms.BoundedDegreeImplMono

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SpecialLinearGroupData

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem cardIdentity_165 (g : ℕ) : Fintype.card (arithmeticAbelianHeights g) = evalSubmoduleSubfield g := by
  rw [evalSubmoduleSubfield, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private def mvPolynomialInProof_987 {σ : Type} (c : ℤ) (P : MvPolynomial (Option σ) ℤ) : MvPolynomial (Option σ) ℤ :=
  ∑ m ∈ P.support, monomial m (c ^ m none * P.coeff m)

private theorem mvPolynomialEqCoeff_28 {σ : Type} (c : ℤ) (P : MvPolynomial (Option σ) ℤ) (m : Option σ →₀ ℕ) :
    (mvPolynomialInProof_987 c P).coeff m = c ^ m none * P.coeff m := by
  classical
  rw [mvPolynomialInProof_987, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, mul_zero]

private theorem aevalIdentity_743 {σ : Type} [Fintype σ] (c : ℤ) (P : MvPolynomial (Option σ) ℤ)
    (z : Option σ → ℂ) :
    aeval z (mvPolynomialInProof_987 c P) = aeval (fun o => Option.elim o ((c : ℂ) * z none) fun i => z (some i)) P := by
  conv_rhs => rw [P.as_sum]
  rw [mvPolynomialInProof_987, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_option, Fintype.prod_option]
  simp only [Option.elim_none, Option.elim_some, algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow,
    mul_pow]
  ring

private theorem totalDegreeBound_15 {σ : Type} {P : MvPolynomial σ ℤ} {a : σ →₀ ℕ}
    (ha : a ∈ P.support) (s : σ) : a s ≤ P.totalDegree :=
  (Finsupp.le_degree s a).trans (le_totalDegree ha)

theorem subalgebraOpensElim (hM : 0 < M) {k H E C δ : ℕ} (hvan : SubalgebraOpensPreimageCondition g M C) (hC : 1 ≤ C)
    (hk : 1 ≤ k) (hH : 2 ^ g ≤ H) (hδ : 0 < δ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) (U : subalgebraOpens g)
    (V : EquivPermCarrier_2 g M → subalgebraOpens g) (hU : U ∈ subalgebraSubalgebraOpens g M)
    (hMatrixIdentity_144 : ∀ x : opensInProof g, U.1 x = x.1 none ^ k * u (matrixInProof_68 x.1))
    (hV : ∀ Γ : ContDiffOnContDiffOnOpensPermData g M, Γ.preimageImpl (V Γ.equivPerm_13) = (δ : ℂ) • U)
    (hPdegInProof : ∀ κ, LeRflToNatCondition M k H E (V κ)) : FrameMatrixCondition_2 (arithmeticAllDegreesForm_5 g M k H E C δ) M k u := by
  classical
  intro f
  let X : Option (Option (arithmeticAbelianHeights g)) → subalgebraOpens g :=
    fun o => Option.elim o ((δ : ℂ) • U) fun i => expInProof_5 M (f i)
  let Y : EquivPermCarrier_2 g M → Option (Option (arithmeticAbelianHeights g)) → subalgebraOpens g :=
    fun κ o => Option.elim o (V κ) fun i => expInProof_71 κ (f i)
  let w : Option (Option (arithmeticAbelianHeights g)) → ℕ := fun o => Option.elim o k fun _ => 1
  have hcard : Fintype.card (Option (Option (arithmeticAbelianHeights g))) = evalSubmoduleSubfield g + 2 := by
    rw [Fintype.card_option, Fintype.card_option, cardIdentity_165]
  have hX : ∀ o, X o ∈ subalgebraSubalgebraOpens g M ∧ MatrixOpensCondition (w o) (X o) := by
    rintro (_ | i)
    · refine ⟨?_, MatrixOpensCondition.smul ⟨u, hMatrixIdentity_144⟩ _⟩
      change (δ : ℂ) • U ∈ subalgebraSubalgebraOpens g M
      rw [Nat.cast_smul_eq_nsmul]
      exact nsmul_mem hU δ
    · exact ⟨expMembership_3 M (f i), expInProof_23 M (f i)⟩
  have hY : ∀ (Γ : ContDiffOnContDiffOnOpensPermData g M) o, Γ.preimageImpl (Y Γ.equivPerm_13 o) = X o := by
    rintro Γ (_ | i)
    · exact hV Γ
    · exact preimageEqExp hM Γ (f i)
  have matInProof_7 : ∀ κ o, LeRflToNatCondition M (w o) H E (Y κ o) := by
    rintro κ (_ | i)
    · exact hPdegInProof κ
    · exact ((expInProof_67 hM (κ.1 (f i))).mono hH (Nat.zero_le E)).smulSubfield hM _
  have hw : ∀ o, 1 ≤ w o ∧ w o ≤ k := by
    rintro (_ | _)
    · exact ⟨hk, le_rfl⟩
    · exact ⟨le_rfl, hk⟩
  obtain ⟨P, hP0, hPdeg, hAevalIdentity_9, hdimLe_2⟩ := pNeTotalDegree_2 hM X Y w (some none) hcard.ge rfl hw
    (Nat.one_le_two_pow.trans hH) hC hX hY matInProof_7 hvan
  rw [hcard] at hPdeg hAevalIdentity_9
  have hOneIdentity_20 : (δ : ℤ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hsub : (mvPolynomialInProof_987 (δ : ℤ) P).support ⊆ P.support := fun m hm => by
    rw [mem_support_iff, mvPolynomialEqCoeff_28] at hm
    exact mem_support_iff.mpr (right_ne_zero_of_mul hm)
  refine ⟨mvPolynomialInProof_987 (δ : ℤ) P, ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp hP0
    intro h
    have h' := congrArg (fun q => q.coeff m) h
    rw [mvPolynomialEqCoeff_28] at h'
    have h'' : (δ : ℤ) ^ m none * P.coeff m = 0 := h'
    exact hm ((mul_eq_zero.mp h'').resolve_left (pow_ne_zero _ hOneIdentity_20))
  · refine ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)).trans
      (hPdeg.trans (Nat.le_add_right _ _))
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hm)
  · refine le_trans ?_ Nat.lt_two_pow_self.le
    calc ∑ a ∈ (mvPolynomialInProof_987 (δ : ℤ) P).support, ((mvPolynomialInProof_987 (δ : ℤ) P).coeff a).natAbs
        ≤ ∑ a ∈ P.support, ((mvPolynomialInProof_987 (δ : ℤ) P).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ a ∈ P.support, δ ^ a none * (P.coeff a).natAbs := by
          simp only [mvPolynomialEqCoeff_28, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      _ ≤ ∑ a ∈ P.support, δ ^ factorialInProof_65 g M (evalSubmoduleSubfield g + 2) k C * (P.coeff a).natAbs :=
          Finset.sum_le_sum fun a ha => Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right hδ ((totalDegreeBound_15 ha none).trans hPdeg))
      _ = δ ^ factorialInProof_65 g M (evalSubmoduleSubfield g + 2) k C * ∑ a ∈ P.support, (P.coeff a).natAbs :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ δ ^ factorialInProof_65 g M (evalSubmoduleSubfield g + 2) k C * ackGt_3 g M (evalSubmoduleSubfield g + 2) k H E C :=
          Nat.mul_le_mul_left _ hAevalIdentity_9
      _ ≤ arithmeticAllDegreesForm_5 g M k H E C δ := by
          rw [arithmeticAllDegreesForm_5, mul_comm]
          exact Nat.le_add_left _ _
  · rintro ⟨μ, τ⟩ hτ
    obtain ⟨x, hMulNonnegIdentity_3, hNormEqLeMaxLeft⟩ := matrixIdentity_48 hτ μ
    have hvalImpl : aeval (fun o => (X o).1 x) P = 0 := by
      have h := comp_aeval_apply (f := X) ((Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x).restrictScalars ℤ) P
      rw [hdimLe_2, map_zero] at h
      exact h.symm
    rw [aevalIdentity_743]
    refine (congrArg (fun z => aeval z P) (funext fun o => ?_)).trans hvalImpl
    rcases o with _ | i
    · change ((δ : ℤ) : ℂ) * (μ ^ k * u τ) = Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x ((δ : ℂ) • U)
      rw [map_smul, smul_eq_mul]
      change _ = _ * U.1 x
      rw [hMatrixIdentity_144, hMulNonnegIdentity_3, hNormEqLeMaxLeft, Int.cast_natCast]
    · change μ * expInProof M τ (f i) = (expInProof_5 M (f i)).1 x
      rw [expEqMatrix, hMulNonnegIdentity_3, hNormEqLeMaxLeft]

end Arithmetic.AbelianHeights.SpecialLinearGroupData
