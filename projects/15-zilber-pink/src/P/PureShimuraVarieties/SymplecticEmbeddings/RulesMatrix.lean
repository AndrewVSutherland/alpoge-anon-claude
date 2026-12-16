import P.PureShimuraVarieties.SymplecticEmbeddings.IMemRules

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings.hMap_21
open Matrix Complex BinaryPolynomialImpl PureShimura.L
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 ofRealIdentity matrixInProof_17 pNeEval)
open Lie (colIdentity)

variable {D : Dt} {g g' : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : Pt g} {i : matrixSymplecticGroup g ℚ}

theorem adjoinMembership_22 (addBound_3 : F.LieSubmoduleCondition) (h : subfieldInProof_2 y U ρ τ i) : ofRealIdentity τ ∈ Algebra.adjoin ℝ (matrixInProof_10 ℝ '' insert i (ρ '' U)) := by
  obtain ⟨a, a1, a2⟩ := (addBound_3 D U y h.re.1.1).2.2.1
  refine Algebra.adjoin_le ?_ (h.ofRealIdentity a a1 a2)
  rintro _ (rfl | rfl)
  · exact matrixMemAdjoin_3 a a1
  · exact Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩

theorem rulesMatrix (l1 : SiegelModularVarieties.coefficientNormImpl) (addBound_3 : F.LieSubmoduleCondition) : SubfieldSubringCondition_2 := fun D g => ⟨0, fun y U ρ τ i h => by
  have t := h.re.2.1
  have p := ((l1 g).1 _ t).2.2.1
  have cBImpl : ∀ b ∈ rulesImpl U ρ i, matrixInProof_10 ℝ b * ofRealIdentity τ = ofRealIdentity τ * matrixInProof_10 ℝ b ∧ ringHomEqSupport b ∈ rulesImpl U ρ i := fun b m =>
    ⟨(mulIdentity_34 (adjoinMembership_22 addBound_3 h) (by rintro _ ⟨c, n, rfl⟩; rw [← map_mul, ← map_mul, m c n])).symm, fun c n => by
      have := mulIdentity_222 (m c n).symm (insertInProof_4 h c n) (insertInProof_4 h c n)
      rw [mul_neg, neg_mul, neg_inj] at this
      exact this.symm⟩
  refine ⟨?_, aEqZero_5 p fun b m => ⟨_, Algebra.subset_adjoin ⟨_, (cBImpl b m).2, matrixIdentity_181 ℝ b⟩, matrixIdentity_244 l1 t t (cBImpl b m).1⟩, cBImpl,
    fun m l _ m0 => le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · obtain ⟨π, a, b, c⟩ := traceIdentity_41 (A := (subalgebraInProof_20 U ρ i).toSubmodule) (aEqZero_5 p fun x m => by
      obtain ⟨z, z1Impl, z2Impl⟩ := adjugateEqX (Q := matrixInProof_17 τ) (s := matrixInProof_10 ℝ '' insert i (ρ '' U)) (by
        rintro _ ⟨c, n, rfl⟩
        rcases n with rfl | ⟨x, a, rfl⟩
        · refine ⟨_, ?_, matrixIdentity_244 l1 t t (cBImpl _ (iMemRules_2 h)).1⟩
          rw [← matrixIdentity_181, insertInProof_4 h _ (.inl rfl), map_neg]
          exact neg_mem (Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩)
        · have := (subringEqValuationSubring l1 D g U ρ y τ h.re _ (submoduleMembership a)).1
          rw [matrixEqCast_3, ← mul_neg] at this
          exact ⟨_, neg_mem (matrixMemAdjoin_3 _ (matrixMemSubmodule_2 h.re.1.1 _ (submoduleMembership a))), this⟩)
        (matrixMemA (fun x m => Algebra.subset_adjoin (Set.mem_image_of_mem _ m)) m)
      exact ⟨z, genBound z1Impl, z2Impl⟩)
    exact ⟨_, _, singleGt π a b c⟩
  · rintro _ (rfl | ⟨x, a, rfl⟩)
    · exact Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inl rfl), rfl⟩
    · exact Subalgebra.smul_mem _ (genBound (matrixMemAdjoin_3 x a.1)) _
  · rintro _ ⟨a, n, rfl⟩
    refine matrixMemA ?_ n
    rintro _ (rfl | ⟨x, a, rfl⟩)
    · exact Algebra.subset_adjoin (.inl rfl)
    · obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
      have d0 : ((d : ℤ) : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d)
      have k : (m : ℚ_[l]) • matrixInProof_30 ρ ℚ_[l] (fun j => ((((d : ℤ) : ℚ) • x) j : ℚ_[l])) ∈ subgroupInProof_8 U ρ i m l :=
        .inr ⟨_, ⟨submoduleMembership_96 (U.smul_mem _ a), fun j => by
          obtain ⟨z, e⟩ := e j
          have : (((d : ℤ) : ℚ) • x) j = (z : ℚ) := by simpa using e.symm
          simp only [this, Rat.cast_intCast]
          exact intCast_mem _ z⟩, rfl⟩
      have k := Subalgebra.smul_mem _ (Algebra.subset_adjoin (R := ℚ_[l]) k) ((m : ℚ_[l]) * (d : ℤ))⁻¹
      rw [matrixEqCast, map_smul, show (((d : ℤ) : ℚ) • ρ x).map Rat.cast = _ from matrixIdentity_83 (K := ℚ_[l]) _ _, smul_smul, smul_smul,
        Rat.cast_intCast, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 m0.ne') d0), one_smul] at k
      exact k⟩

end PureShimura.SymplecticEmbeddings.hMap_21
