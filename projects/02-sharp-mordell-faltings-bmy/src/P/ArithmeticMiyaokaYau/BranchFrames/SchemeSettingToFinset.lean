import P.ArithmeticMiyaokaYau.BranchFrames.FrameConst

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem schemeSettingToFinset : RegularValCondition := by
  intro cl or re k K _ _ _ _ X s b hb z J w hJImpl
  obtain ⟨-, -, -, h1, -⟩ := or k K X s b hb
  have h2 (φ) : schemeSetting X z J φ = ∑ y ∈ (h1 J.1).toFinset, y.val φ * y.val (z 0) ^ J.2.1 * y.val (z 1) ^ J.2.2 :=
    finsum_mem_eq_finite_toFinset_sum _ (h1 J.1)
  have h3 (φ : X.R w 0) (y) (hy : y ∈ (h1 J.1).toFinset) : SrcCompatAevalIffTgtData y φ.1 (y.val φ.1) :=
    have h := SrcCompatAevalIffTgtData.leTransZeroLeOne cl ((h1 J.1).mem_toFinset.mp hy)
    ⟨((re k K X s b hb w φ φ.2).2.2.2 y h.1 (h.2 ▸ hJImpl)).1, rfl⟩
  obtain ⟨μ, hμ⟩ := LinearMap.exists_extend (p := X.R w 0) (
    { toFun φ := schemeSetting X z J φ
      map_add' φ ψ := by
        simp only [h2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y hy => by rw [Submodule.coe_add, ((h3 φ y hy).add cl (h3 ψ y hy)).2]; ring
      map_smul' c φ := by
        simp only [h2, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun y hy => by rw [Submodule.coe_smul, ((h3 φ y hy).smul cl c).2]; ring } :
    X.R w 0 →ₗ[k] k)
  exact ⟨μ, fun φ hφ => LinearMap.congr_fun hμ ⟨φ, hφ⟩⟩

end Arithmetic.Parshin.DataImpl
