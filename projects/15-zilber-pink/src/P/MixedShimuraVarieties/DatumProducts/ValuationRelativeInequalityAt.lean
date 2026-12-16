import P.MixedShimuraVarieties.DatumProducts.MatrixSubmoduleCompletionCondition
import P.MixedShimuraVarieties.DatumProducts.Subalgebra
import P.MixedShimuraVarieties.DatumProducts.EvalRenameOver
import P.MixedShimuraVarieties.MixedCaseAssembly.MatrixRadicalDecreasingBy

set_option autoImplicit false
namespace MixedShimuraBounds.LieSubmoduleSubmoduleCondition
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData
theorem valGt (a : SubmoduleFrameSubalgebraEmbGraphData) {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {𝒯} (b : B.D.Base M θ 𝒯) (M0 : 0 < M)
    (h3 : 3 ∣ M) (go : ∃ c 𝒯, OptimalSubvarieties.ValuationCondition g M c 𝒯) (finsuppAntidiagIffDegree : ∃ 𝒯, SiegelModularVarieties.F.ModelInProof (B.X r) (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) 𝒯) 
    (al : ∀ (l : B.L r) x, SubSubmoduleCondition l x → SiegelModularVarieties.F.Subvariety (B.X r) (SiegelModularVarieties.F.isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (fixedFieldMemIcc M (submoduleSubmodule l x)) ∧
      SiegelModularVarieties.F.dim (B.X r) (SiegelModularVarieties.F.isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (fixedFieldMemIcc M (submoduleSubmodule l x)) = minpolyIdentity l x) : matrixInProof_25 B r M θ := by
  refine ⟨⟨M0, h3, go, _, b⟩, finsuppAntidiagIffDegree, fun x u z v => ?_, al⟩
  obtain ⟨c, 𝒮, go⟩ := go
  obtain ⟨_, finsuppAntidiagIffDegree⟩ := finsuppAntidiagIffDegree
  have submoduleInProof_8 := a.b.extInProof_2 g r M c 𝒮 go
  refine ⟨fun p => ?_, ?_⟩
  · obtain ⟨p1, p2⟩ := MixedShimura.M.neIffMulNeZeroIff_2 p (finsuppAntidiagIffDegree.ne _ v)
    obtain ⟨γ, c, e⟩ := submoduleInProof_8.sep _ u.1 _ v.1 p1
    obtain ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    exact ⟨γ, c, δ, d, x, rfl, Prod.ext e e'⟩
  · rintro ⟨γ, c, δ, d, y, rfl, rfl⟩
    exact MixedShimura.T.mulNeZeroMulMulMulCommMap (((submoduleInProof_8.mem γ).1 c).2 _ u.1) ((b.sep _ u.2 _ v.2).2 ⟨δ, d, rfl⟩)
theorem subIsSymm {r : ℕ} : ∀ S ∈ (⊥ : OptimalSubvarieties.Sub r), S.IsSymm := fun S u => by rw [show S = 0 from u]; exact Matrix.isSymm_zero
theorem aevalIdentityElim (a : SubmoduleFrameSubalgebraEmbGraphData) (f : ModSpecTheory.subgroupRingAut 7) : SubringBaseCondition_2 := fun g M l r B κ _ θ 𝒯 b =>
  have h3 := ModSpecTheory.aevalIdentity_8 l
  (f.lb.valueEqZero_17 g M l r ⊥ subIsSymm).elim fun 𝒟 =>
    valGt a b l.1 h3 (f.lb.good g M l) (f.fderivGt g M l r ⊥ 𝒟 h3 B κ θ 𝒯 b).1 (f.aevalEqZero_6 g M l r ⊥ 𝒟 h3 B κ θ 𝒯 b)
theorem valuationRelativeInequalityAt (a : SubmoduleFrameSubalgebraEmbGraphData) (sumMemMap : SubMembershipIsFormCondition) (fderivGt : InfinitePlaceModelCondition) (al : MatrixOptCondition) : BaseMatrixCondition := fun g =>
  OptimalSubvarieties.PrimesPminLogPminData.mono (OptimalSubvarieties.PrimesPminLogPminData.depGt (OptimalSubvarieties.PrimesPminLogPminData.depGt (a.b.extInProof_13 g) (a.b.conjInProof_8 g)) (OptimalSubvarieties.PrimesPminLogPminData.depGt (fderivGt g) (aevalEqZero_6 a sumMemMap fderivGt al g)))
    fun _ M0 ⟨⟨go, mu⟩, fderivGt, al⟩ h3 r B κ _ θ 𝒯 b => (mu r ⊥ subIsSymm).elim fun 𝒟 =>
      valGt a b M0 h3 go (fderivGt r ⊥ 𝒟 h3 B κ θ 𝒯 b).1 (al r ⊥ 𝒟 h3 B κ θ 𝒯 b)
end MixedShimuraBounds.LieSubmoduleSubmoduleCondition
