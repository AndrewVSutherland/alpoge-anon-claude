module

public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition2
public import P.WittLinearExtension.TeichmullerWords.Epsilon
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.StableGL

@[expose] public section

open Filter
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace PrimeNeZeroCondition_21

open ArithmeticAllDegreesFormCondition_15

theorem subfieldGe {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} (h : subgroupEquiv) {x y : W.M.F} {c : ℝ}
    (hn : CondSuccCondition x y c) : CondSuccCondition (h • x) (h • y) c :=
  (isHomogeneousIff (W.rank_act h)).2 hn


theorem submoduleSubfield_27 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : subgroupEquiv} {g : stableGLModPow p m} {i k c : ℕ} {w : IsUnitRealZMODConditionCarrier p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : valuationStrictBound g (hyp 1 0) = hyp 1 0) (hgi : g.1 (basisVec k) i = 0)
    (zMod_270 : moveVar h (isHomogeneousIdentity ι (basisVec k : VectorModPow p m)) = isHomogeneousIdentity ι (g.1 (basisVec k))) :
    let a : VectorModPow p m := (p : ZMod (p ^ (m + 1))) ^ c • basisVec k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ moveVar h (isHomogeneousIdentity ι a) = isHomogeneousIdentity ι (g.1 a) := by
  intro a
  have hk0Impl : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm hk0Impl), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact valueEqZero_152 hH (off 0 (Ne.symm hk0Impl))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, _root_.smul_zero]
  · simp only [a, map_smul, isHomogeneousIdentity, ResidueGeometry.mulEqMvPolynomial]
    funext ω
    have e := congrFun zMod_270 ω
    simp only [moveVar, Function.comp_apply, isHomogeneousIdentity] at e ⊢
    rw [e]

end PrimeNeZeroCondition_21

open PrimeNeZeroCondition_21 ArithmeticAllDegreesFormCondition_15 in
theorem limLam_2 : PrimeNeZeroCondition_21 := by
  intro lim uniformMordellCountSharpEqRoot linkInProof_5 hz linkInProof_6 p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs hi0Impl hw0 hwi hg0 hH
    algebraMapInProof_147 hvar hfix
  obtain ⟨u, hu, huw⟩ := uniformMordellCountSharpEqRoot p m w
  have encodeBound : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      moveVar h (isHomogeneousIdentity ι l.1) = isHomogeneousIdentity ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact submoduleSubfield_27 hw0 hwi hk hH (algebraMapInProof_147 k hk).1 (algebraMapInProof_147 k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have hCoeffEqHu : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (encodeBound y hy).2.2.1
  have hc' : (wittVectorTeichmuller u').RealZMODCondition (m + 1) (sumMvPolynomial g w) :=
    realZMODConditionV (realZMODCondition (realZMODConditionGt g u)) (realZMODCondition_2 g huw)
  have step : ∀ E, h • isHomogeneousInProof hφ (X.a s • X.finrankEqSubmodule E (submoduleSubfieldSubfield E u)) = isHomogeneousInProof hφ (X.a s • X.finrankEqSubmodule E (submoduleSubfieldSubfield E u')) :=
    fun E => by
      have e := linkInProof_5 hz linkInProof_6 p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E (submoduleSubfieldSubfield E u) hs hi0Impl
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact encodeBound y hy) hvar hfix
      rw [e]
      simp [u', submoduleSubfieldSubfield, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (encodeBound l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (sumMvPolynomial g w) hCoeffEqHu hc'
  have t₁ : AtTopCondition_2 p (fun E => isHomogeneousInProof hφ (X.a s • X.finrankEqSubmodule E (submoduleSubfieldSubfield E u'))) (h • isHomogeneousInProof hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact subfieldGe h ((isHomogeneousIff hφ).2 (hE.smul _))⟩
  have t₂ : AtTopCondition_2 p (fun E => isHomogeneousInProof hφ (X.a s • X.finrankEqSubmodule E (submoduleSubfieldSubfield E u')))
      (isHomogeneousInProof hφ (X.a s • O.pt (sumMvPolynomial g w))) :=
    ⟨c₂, h₂.mono fun E hE => (isHomogeneousIff hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
