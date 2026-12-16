module
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
import P.Framework.GaussianModels.StepRankIntegrals.DirectSumSubmodules3
import P.Framework.GaussianModels.StepRankIntegrals.SMembership

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace ClosedSubmoduleSystem

structure Action (T : ClosedSubmoduleSystem) (Γ : Type) [Group Γ] where
  app : Γ → ∀ {ι : Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul : ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g * h) S = app g (app h S)
  rel : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o : ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  inf_comap : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S ⊓ B.comap t) = app g S ⊓ (app g B).comap t
  directSum : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.directSum B) = (app g S).directSum (app g B)
  scale : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.scale t S) = T.scale t (app g S)

namespace Action
variable {T : ClosedSubmoduleSystem} {Γ : Type} [Group Γ] (a : T.Action Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem appEqS (g : Γ) (hS : S ∈ T.C ι) : a.app g⁻¹ (a.app g S) = S := by
  rw [← a.mul g⁻¹ g S hS, inv_mul_cancel, a.one S hS]
theorem appEqS_2 (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul g g⁻¹ S hS, mul_inv_cancel, a.one S hS]
theorem valuationIffComap (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' := by
  constructor <;> intro h <;> apply T.strict
  · rw [← a.rel g S hS S' hS']; exact T.rel_eq_zero_of_le h
  · rw [a.rel g S hS S' hS']; exact T.rel_eq_zero_of_le h
private theorem appIff_2 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    S ≤ a.app g S' ↔ a.app g⁻¹ S ≤ S' := by
  rw [← a.valuationIffComap g (a.mem _ _ hS) hS', a.appEqS_2 g hS]
theorem degreeOfLeN (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  have hI := (T.C ι).inf_mem hS hS'
  have hJImpl := (T.C ι).inf_mem (a.mem g S hS) (a.mem g S' hS')
  refine le_antisymm (le_inf ((a.valuationIffComap g hI hS).2 inf_le_left) ((a.valuationIffComap g hI hS').2 inf_le_right)) ?_
  rw [a.appIff_2 g hJImpl hI]
  exact le_inf ((a.appIff_2 g hJImpl hS).1 inf_le_left) ((a.appIff_2 g hJImpl hS').1 inf_le_right)
theorem numberFieldEqOne (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  have h := T.bot_mem' ι
  exact le_bot_iff.1 (((a.valuationIffComap g h (a.mem _ _ h)).2 bot_le).trans_eq (a.appEqS_2 g h))
theorem relIdentity_68 (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ hSSIdentityMem S hS, a.o]
theorem relIdentity_86 (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ hSSIdentityMem, a.o]
theorem appMembership (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.L_le_C ι hS
  rw [relIff (a.mem g S hC), a.relIdentity_68 g hC]
  exact (relIff hC).1 hS
theorem integralIdentity (g : Γ) (hS : S ∈ T.L ι) : T.toLatticeSystem.logIndex (a.app g S) = T.toLatticeSystem.logIndex S := by
  rw [LatticeSystem.logIndex, LatticeSystem.logIndex, a.relIdentity_68 g (T.L_le_C ι hS), a.relIdentity_86 g (T.L_le_C ι hS)]
theorem appIdentity_8 (g : Γ) (t : ℝ) : a.app g (T.scale t (T.o.pow ι)) = T.scale t (T.o.pow ι) := by
  rw [a.scale g t _ hSSIdentityMem, a.o]
theorem appIdentity_4 (g : Γ) (h : T.IsPure S) : T.IsPure (a.app g S) ∧ T.localRank (a.app g S) = T.localRank S := by
  obtain ⟨hS, ho, hw⟩ := h
  have hp : ∀ t, T.scale t (T.o.pow ι) ∈ T.C ι := fun t => T.scale_mem_C t _ hSSIdentityMem
  refine ⟨⟨a.mem g S hS, ((a.valuationIffComap g hS hSSIdentityMem).2 ho).trans (a.o g ι).le, fun t ht => ?_⟩, ?_⟩
  · rw [← a.appIdentity_8 g t, ← a.degreeOfLeN g hS (hp t), hw t ht, a.scale g t S hS]
  · rw [ClosedSubmoduleSystem.localRank, ClosedSubmoduleSystem.localRank, ← a.rel g S hS _ (hp 1), a.appIdentity_8]
private theorem inrBoundLeApp (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.inrBound (a.app g S) ≤ a.app g (T.inrBound S) := by
  obtain ⟨hp, hle, -⟩ := inrBoundBound hS ho
  exact inrBoundBound_2 (a.mem g S hS) (a.appIdentity_4 g hp).1 ((a.valuationIffComap g hS hp.1).2 hle)
theorem inrBound (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.inrBound S) = T.inrBound (a.app g S) := by
  have hS' := a.mem g S hS
  have ho' : a.app g S ≤ T.o.pow ι := ((a.valuationIffComap g hS hSSIdentityMem).2 ho).trans (a.o g ι).le
  have hp := (inrBoundBound hS' ho').1.1
  have key := a.inrBoundLeApp g⁻¹ hS' ho'
  rw [a.appEqS g hS] at key
  refine le_antisymm ?_ (a.inrBoundLeApp g hS ho)
  rw [← a.appEqS_2 g hp, a.valuationIffComap g (inrBoundBound hS ho).1.1 (a.mem _ _ hp)]
  exact key
theorem appInProof_3 (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.SubCondition_4 s S) :
    T.SubCondition_4 (a.app g '' s) (a.app g S) := by
  obtain ⟨hS, low, hLow_6⟩ := h
  refine ⟨a.mem g S hS, ?_, fun B hB hB' => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (a.valuationIffComap g hS (hs A hA)).2 (low A hA)
  · rw [a.appIff_2 g hB hS]
    exact hLow_6 _ (a.mem _ _ hB) fun A hA => (a.appIff_2 g hB (hs A hA)).1 (hB' _ ⟨A, hA, rfl⟩)

def hasLineDerivAtGtAdd (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.appMembership g A.2⟩
theorem subtypeIntegralIdentityEq (g : Γ) (A B : T.L Unit) : a.hasLineDerivAtGtAdd g (A ⊓ B) = a.hasLineDerivAtGtAdd g A ⊓ a.hasLineDerivAtGtAdd g B :=
  Subtype.ext (a.degreeOfLeN g (T.L_le_C _ A.2) (T.L_le_C _ B.2))
theorem integralIdentityShiftEq (g : Γ) (A : T.L Unit) : val (a.hasLineDerivAtGtAdd g A) = val A := a.integralIdentity g A.2
private theorem shiftEqMvPolynomial (s : ℝ) (A : T.L Unit) : (ShiftLattice.shift s A).1 = T.scale (-s) A.1 := by
  show (T.shift s Unit A).1 = _
  rw [T.scale_eq_shift_neg, neg_neg]
theorem shiftIdentity_21 (g : Γ) (s : ℝ) (A : T.L Unit) : a.hasLineDerivAtGtAdd g (ShiftLattice.shift s A) = ShiftLattice.shift s (a.hasLineDerivAtGtAdd g A) := by
  apply Subtype.ext
  show a.app g (ShiftLattice.shift s A).1 = (ShiftLattice.shift s (a.hasLineDerivAtGtAdd g A)).1
  rw [shiftEqMvPolynomial, shiftEqMvPolynomial]
  exact a.scale g _ _ (T.L_le_C _ A.2)
theorem baseIdentity_5 (g : Γ) : a.hasLineDerivAtGtAdd g ShiftLattice.base = ShiftLattice.base := Subtype.ext (a.o g Unit)
private theorem relIdentity_101 (g : Γ) (A B : T.L Unit) : RealValuedLattice.rel (a.hasLineDerivAtGtAdd g A) (a.hasLineDerivAtGtAdd g B) = RealValuedLattice.rel A B := by
  rw [RealValuedLattice.rel, RealValuedLattice.rel, ← a.subtypeIntegralIdentityEq, a.integralIdentityShiftEq, a.integralIdentityShiftEq]
theorem shiftBound_4 (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.hasLineDerivAtGtAdd g n.pt ≤ ShiftLattice.shift s (a.hasLineDerivAtGtAdd g n.pt) := by
  rw [← a.shiftIdentity_21]
  exact (a.valuationIffComap g (T.L_le_C _ n.pt.2) (T.L_le_C _ (ShiftLattice.shift s n.pt).2)).2 (n.chain s hs)
theorem integrableOnGtRel_8 (g : Γ) (n : T.X) : IntegrableOn
    (fun r => RealValuedLattice.rel (a.hasLineDerivAtGtAdd g n.pt) (ShiftLattice.shift r ShiftLattice.base)) (Set.Ioi 0) := by
  refine n.integrableOn_rel_pt_shift_base.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [← a.relIdentity_101 g n.pt, a.shiftIdentity_21, a.baseIdentity_5]
theorem integrableOnGtRel_5 (g : Γ) (n : T.X) : IntegrableOn
    (fun r => RealValuedLattice.rel ShiftLattice.base (ShiftLattice.shift r (a.hasLineDerivAtGtAdd g n.pt))) (Set.Ioi 0) := by
  refine n.integrableOn_rel_base_shift_pt.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [← a.relIdentity_101 g ShiftLattice.base, a.baseIdentity_5, a.shiftIdentity_21]
def shiftBoundSubtype (g : Γ) (n : T.X) : T.X := ⟨a.hasLineDerivAtGtAdd g n.pt, a.shiftBound_4 g n, a.integrableOnGtRel_8 g n, a.integrableOnGtRel_5 g n⟩
theorem nIdentity_21 (n : T.X) : a.shiftBoundSubtype 1 n = n := L2Point.ext (Subtype.ext (a.one _ (T.L_le_C _ n.pt.2)))
theorem mulIdentity_475 (g h : Γ) (n : T.X) : a.shiftBoundSubtype (g * h) n = a.shiftBoundSubtype g (a.shiftBoundSubtype h n) := L2Point.ext (Subtype.ext (a.mul g h _ (T.L_le_C _ n.pt.2)))
theorem isometryInProof_3 (g : Γ) : Isometry (a.shiftBoundSubtype g) := Isometry.of_dist_eq fun n n' => by
  simp only [L2Point.distEqIoi, L2Point.shiftedRelativeRank, shiftBoundSubtype, ← a.shiftIdentity_21, a.relIdentity_101]
theorem baseIdentityMulActionEq (g : Γ) : a.shiftBoundSubtype g L2Point.o = L2Point.o := L2Point.ext (a.baseIdentity_5 g)
def mulActionInProof : MulAction Γ T.X where
  smul := a.shiftBoundSubtype
  one_smul := a.nIdentity_21
  mul_smul := a.mulIdentity_475
theorem existsToFunInvFun : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.shiftBoundSubtype g n :=
  ⟨{ toFun := fun g => ⟨⟨a.shiftBoundSubtype g, a.shiftBoundSubtype g⁻¹, fun n => by rw [← a.mulIdentity_475, inv_mul_cancel, a.nIdentity_21],
       fun n => by rw [← a.mulIdentity_475, mul_inv_cancel, a.nIdentity_21]⟩, a.isometryInProof_3 g⟩
     map_one' := IsometryEquiv.ext a.nIdentity_21
     map_mul' := fun g h => IsometryEquiv.ext (a.mulIdentity_475 g h) }, fun _ _ => rfl⟩
end Action

theorem subEqApp (T : ClosedSubmoduleSystem) {A : Type} (U : A → T.Sub Unit) (gen : T.toLatticeSystem.GeneralPositionImpl U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (integralIdentity : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), ValuationSubringFintyCondition v →
      T.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => U (ψ g (α i))) = T.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.scale t (U α) ∧ ∀ g, U (ψ g α') = T.scale t (U (ψ g α))) :
    ∃ a : T.Action Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, IsomTendstoInvNatNhdsZeroTheory.SymMapSymSymMapData U fun α => U (ψ g α) := fun g =>
    { gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        have h := (GenDirectSumSubmodulesMatrixSubCases.integralIdentityIdentity_7 T.toLatticeSystem T.toLatticeSystem U (fun α => U (ψ g α)) gen.1 (fun α => gen.1 _) 1
          (fun v α hvImpl => by simpa using integralIdentity g v α hvImpl) e e').2
        simpa using h
      base := let ⟨α, h, h'⟩ := base; ⟨α, h, h' g⟩
      shift := fun t α => let ⟨α', h, h'⟩ := shift t α; ⟨α', h, h' g⟩ }
  have c1 : IsomTendstoInvNatNhdsZeroTheory.SymMapSymSymMapData U U := by
    have h := c 1
    rwa [show (fun α => U (ψ 1 α)) = U from funext one] at h
  have comp : ∀ g h, ((fun α => U (ψ g α)) ∘ ψ h) = fun α => U (ψ (g * h) α) :=
    fun g h => funext fun α => (mul g h α).symm
  have gEqInl : ∀ g {ι : Type} [Fintype ι], ∀ Y ∈ T.C ι, ∃ X, IsomTendstoInvNatNhdsZeroTheory.SubInfinitePlaceBasicTagCases U (fun α => U (ψ g α)) X Y := by
    intro g ι _ Y hY
    have h₁ := (c g⁻¹).diteEqLeft hY
    have h₂ := (c g).diteEqLeft h₁.right
    have h₃ := (c g).sInProof (f := ψ g⁻¹) h₁ h₂
    rw [comp, mul_inv_cancel, show (fun α => U (ψ 1 α)) = U from funext one] at h₃
    exact ⟨_, c1.isomorphicImpl h₃ (IsomTendstoInvNatNhdsZeroTheory.SubInfinitePlaceBasicTagCases.reflImpl gen hY) ▸ h₂⟩
  refine ⟨{ app := fun g {ι} [Fintype ι] S => (c g).eNNRealIdentity S
            mem := fun g {ι} [Fintype ι] S hS => ((c g).diteEqLeft hS).right
            one := fun {ι} [Fintype ι] S hS => (c 1).isomorphicEq (by
              rw [show (fun α => U (ψ 1 α)) = U from funext one]; exact IsomTendstoInvNatNhdsZeroTheory.SubInfinitePlaceBasicTagCases.reflImpl gen hS)
            mul := fun g h {ι} [Fintype ι] S hS => (c (g * h)).isomorphicEq (by
              have h' := (c g).sInProof (f := ψ h) ((c h).diteEqLeft hS) ((c g).diteEqLeft ((c h).diteEqLeft hS).right)
              rwa [comp] at h')
            rel := fun g {ι} [Fintype ι] S hS S' hS' => (c g).idealIdentity_5 ((c g).diteEqLeft hS) ((c g).diteEqLeft hS')
            o := fun g ι [Fintype ι] => (c g).isomorphicEq (c g).subtypeInProof
            sup := fun g {ι} [Fintype ι] S hS S' hS' => (c g).isomorphicEq (((c g).diteEqLeft hS).submoduleEqTop ((c g).diteEqLeft hS'))
            map := fun g {ι κ} [Fintype ι] [Fintype κ] t S hS => (c g).isomorphicEq ((c g).baseMem t ((c g).diteEqLeft hS))
            inf_comap := fun g {ι κ} [Fintype ι] [Fintype κ] t S hS B hB =>
              (c g).isomorphicEq ((c g).comapSubmodule_9 (gEqInl g) t ((c g).diteEqLeft hS) ((c g).diteEqLeft hB))
            directSum := fun g {ι κ} [Fintype ι] [Fintype κ] S hS B hB => (c g).isomorphicEq (((c g).diteEqLeft hS).directSumSubmodules ((c g).diteEqLeft hB))
            scale := fun g t {ι} [Fintype ι] S hS => (c g).isomorphicEq ((c g).subIdentity_83 t ((c g).diteEqLeft hS)) },
    fun g α => (c g).isomorphicEq ((c g).genMem α)⟩
end ClosedSubmoduleSystem

end ArithmeticProofFramework
