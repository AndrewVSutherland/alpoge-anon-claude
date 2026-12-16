module
public import P.RationalPointApproximation.PlaceApproximation.MvPolynomialEqLam

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl

section Closed

variable {T : ClosedSubmoduleSystem} {Λ : T.Sub Unit} (h : ElimInrCondition T Λ) {Γ Γ' : Type} [Group Γ] [Group Γ'] (a : T.Action Γ')
  (f : Γ →* Γ')

private theorem appBound_7 (g : Γ') {Λ₀ Λ₁ : T.Sub Unit} (h₀ : Λ₀ ∈ T.C Unit) (hg : a.app g Λ₀ = Λ₁)
    (ι : Type) [Fintype ι] (hP : Λ₀.pow ι ∈ T.C ι) : a.app g (Λ₀.pow ι) ≤ Λ₁.pow ι := by
  have key : ∀ i : ι, a.app g (Λ₀.pow ι) ≤ Λ₁.comap (selImpl ℤ fun _ : Unit => i) := by
    intro i
    have hle : Λ₀.pow ι ≤ Λ₀.comap (selImpl ℤ fun _ : Unit => i) := by
      rw [SubmoduleSystem.Sub.powEqENNReal]
      exact Finset.inf_le (Finset.mem_univ i)
    have e := a.inf_comap g (selImpl ℤ fun _ : Unit => i) (Λ₀.pow ι) hP Λ₀ h₀
    rw [inf_eq_left.mpr hle, hg] at e
    rw [e]
    exact inf_le_right
  rw [SubmoduleSystem.Sub.powEqENNReal Λ₁]
  exact Finset.le_inf fun i _ => key i

private theorem appIdentity_59 (g : Γ') {Λ₀ Λ₁ : T.Sub Unit} (h₀ : Λ₀ ∈ T.C Unit) (hg : a.app g Λ₀ = Λ₁)
    (ι : Type) [Fintype ι] (hP : Λ₀.pow ι ∈ T.C ι) (hP' : Λ₁.pow ι ∈ T.C ι) :
    a.app g (Λ₀.pow ι) = Λ₁.pow ι := by
  apply le_antisymm (appBound_7 a g h₀ hg ι hP)
  have h₁ : Λ₁ ∈ T.C Unit := hg ▸ a.mem g Λ₀ h₀
  have hg' : a.app g⁻¹ Λ₁ = Λ₀ := by
    rw [← hg]
    exact a.appEqS g h₀
  have hle := appBound_7 a g⁻¹ h₁ hg' ι hP'
  calc Λ₁.pow ι = a.app g (a.app g⁻¹ (Λ₁.pow ι)) := (a.appEqS_2 g hP').symm
    _ ≤ a.app g (Λ₀.pow ι) := (a.valuationIffComap g (a.mem g⁻¹ _ hP') hP).mpr hle

include h in
theorem appIdentity_55 {g : Γ'} (hg : a.app g Λ = Λ) (ι : Type) [Fintype ι] : a.app g (Λ.pow ι) = Λ.pow ι := by
  have hΛ : Λ ∈ T.C Unit := T.L_le_C Unit h.1
  have hP : Λ.pow ι ∈ T.C ι := T.L_le_C ι (subUnivIdentityMem h ι)
  exact appIdentity_59 a g hΛ hg ι hP hP

def appMem_2 (hf : ∀ g, a.app (f g) Λ = Λ) : (T.isTranscendenceBasisInProof Λ h).Action Γ where
  app g := a.app (f g)
  mem g := a.mem (f g)
  one := fun S hS => by rw [map_one]; exact a.one S hS
  mul := fun g g' _ _ S hS => by rw [map_mul]; exact a.mul _ _ S hS
  rel g := a.rel (f g)
  o := fun g ι _ => appIdentity_55 h a (hf g) ι
  sup g := a.sup (f g)
  map g := a.map (f g)
  inf_comap g := a.inf_comap (f g)
  directSum g := a.directSum (f g)
  scale g := a.scale (f g)

private theorem appInProof_6 (g : Γ') {Λ₀ : T.Sub Unit} (h₀ : ElimInrCondition T Λ₀) : ElimInrCondition T (a.app g Λ₀) := by
  obtain ⟨hL, φ, h₁, h₂⟩ := h₀
  have hC : Λ₀ ∈ T.C Unit := T.L_le_C Unit hL
  have ho : T.o.pow Unit = T.o := ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity T.o
  have hφ : T.scale φ (T.o.pow Unit) ∈ T.C Unit := T.scale_mem_C φ _ ArithmeticProofFramework.ClosedSubmoduleSystem.hSSIdentityMem
  have hφ' : T.scale (-φ) (T.o.pow Unit) ∈ T.C Unit := T.scale_mem_C (-φ) _ ArithmeticProofFramework.ClosedSubmoduleSystem.hSSIdentityMem
  refine ⟨a.appMembership g hL, φ, ?_, ?_⟩
  · have e := (a.valuationIffComap g hφ hC).mpr (by rw [ho]; exact h₁)
    rw [a.appIdentity_8, ho] at e
    exact e
  · have e := (a.valuationIffComap g hC hφ').mpr (by rw [ho]; exact h₂)
    rw [a.appIdentity_8, ho] at e
    exact e

private theorem appInProof_5 (g : Γ') {Λ₀ : T.Sub Unit} (hC : Λ₀ ∈ T.C Unit) (h₀ : ElimInrCondition T (a.app g Λ₀)) :
    ElimInrCondition T Λ₀ := by
  have e := appInProof_6 a g⁻¹ h₀
  rwa [a.appEqS g hC] at e

end Closed

section Block

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓) {Γ : Type} [Group Γ] (a : B.T.Action Γ)
  (elimInProof_8 : FiniteMassSubmoduleSystem.ClosedAppSubAppData Γ M)

private theorem unfoldDenseUnivEq (g : Γ) (z : M.F) : (elimInProof_8.linearMapIff g z).shiftByNegFirstMoment = elimInProof_8.linearMapIff g z.shiftByNegFirstMoment := by
  have hm : (elimInProof_8.linearMapIff g z).firstMoment = z.firstMoment := by
    unfold L2Filtration.firstMoment
    rw [show (elimInProof_8.linearMapIff g z).rankMeasure = z.rankMeasure from FiniteMassSubmoduleSystem.coneIdentity_3 (elimInProof_8.hom g) (elimInProof_8.logLeNatAbs g Unit) z]
  unfold L2Filtration.shiftByNegFirstMoment
  rw [hm]
  apply L2Filtration.xEqY_3 dense_univ
  intro c _
  simp [L2Filtration.natAbsEqStep, FiniteMassSubmoduleSystem.ClosedAppSubAppData.stepEqApp]

private theorem hnIdentity (hEqInProof_34 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ),
      a.app g (B.grpOver S) = B.grpOver ((elimInProof_8.hom g).app κ S))
    (g : Γ) {n : B.T.toLatticeSystem.X} (hn : ElimInrCondition B.T n.pt.1) (hn' : ElimInrCondition B.T (a.shiftBoundSubtype g n).pt.1)
    (y : M.F) (hy : (Set.range y.step).Finite) :
    algebraicIndependentEqZero hn' ((B.isTranscendenceBasisInProof (a.shiftBoundSubtype g n).pt.1 hn').surjectiveIffValuation.realizeFiltration (elimInProof_8.linearMapIff g y)) =
      a.shiftBoundSubtype g (algebraicIndependentEqZero hn ((B.isTranscendenceBasisInProof n.pt.1 hn).surjectiveIffValuation.realizeFiltration y)) := by
  set v₁ := (B.isTranscendenceBasisInProof n.pt.1 hn).surjectiveIffValuation with hv₁
  set v₂ := (B.isTranscendenceBasisInProof (a.shiftBoundSubtype g n).pt.1 hn').surjectiveIffValuation with hv₂
  have hfy : (Set.range (elimInProof_8.linearMapIff g y).step).Finite := by
    have e : (elimInProof_8.linearMapIff g y).step = (elimInProof_8.hom g).app Unit ∘ y.step := funext fun c => elimInProof_8.stepEqApp g y c
    rw [e, Set.range_comp]
    exact hy.image _
  have l₁ := v₁.isLUB_realizeFiltration y hy
  have l₂ := v₂.isLUB_realizeFiltration (elimInProof_8.linearMapIff g y) hfy
  have hmem : ∀ β : ℝ, B.T.scale (-β) (subInProof_104 hn (B.grpOver (y.step β))) ∈ B.T.C Unit := fun β =>
    B.T.scale_mem_C (-β) _ (v₁.pure (y.step β)).1
  have hsetImpl : ∀ β : ℝ, B.T.scale (-β) (subInProof_104 hn' (B.grpOver ((elimInProof_8.hom g).app Unit (y.step β)))) =
      a.app g (B.T.scale (-β) (subInProof_104 hn (B.grpOver (y.step β)))) := by
    intro β
    have hX := (B.hGrpOverIdentity (y.step β)).1
    have hX' := (B.hGrpOverIdentity ((elimInProof_8.hom g).app Unit (y.step β))).1
    set E := max (valuationLePow hn) (valuationLePow hn')
    rw [← closedSubmoduleSystemEq hn hX (le_max_left _ _), ← closedSubmoduleSystemEq hn' hX' (le_max_right _ _), ← hEqInProof_34,
      ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity, ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity]
    have hXC : B.grpOver (y.step β) ∈ B.T.C Unit := hX.1
    have hECImpl : B.T.scale (-E) (B.grpOver (y.step β)) ∈ B.T.C Unit := B.T.scale_mem_C (-E) _ hXC
    have hnCImpl : n.pt.1 ∈ B.T.C Unit := B.T.L_le_C Unit n.pt.2
    rw [a.scale g (-β) _ ((B.T.C Unit).inf_mem hnCImpl hECImpl), a.degreeOfLeN g hnCImpl hECImpl, a.scale g (-E) _ hXC]
    rfl
  have hℓ₁ : (v₁.realizeFiltration y).pt.1 ∈ B.T.C Unit := B.T.L_le_C Unit (v₁.realizeFiltration y).pt.2
  have hℓ₂ : (v₂.realizeFiltration (elimInProof_8.linearMapIff g y)).pt.1 ∈ B.T.C Unit := B.T.L_le_C Unit (v₂.realizeFiltration (elimInProof_8.linearMapIff g y)).pt.2
  apply L2Point.ext
  apply Subtype.ext
  change (algebraicIndependentEqZero hn' (v₂.realizeFiltration (elimInProof_8.linearMapIff g y))).pt.1 = a.app g (algebraicIndependentEqZero hn (v₁.realizeFiltration y)).pt.1
  have e₁ : (algebraicIndependentEqZero hn' (v₂.realizeFiltration (elimInProof_8.linearMapIff g y))).pt.1 = (v₂.realizeFiltration (elimInProof_8.linearMapIff g y)).pt.1 := subtypeEqInProof hn' _
  have e₂ : (algebraicIndependentEqZero hn (v₁.realizeFiltration y)).pt.1 = (v₁.realizeFiltration y).pt.1 := subtypeEqInProof hn _
  rw [e₁, e₂]
  apply le_antisymm
  · apply l₂.2
    rintro _ ⟨β, rfl⟩
    change B.T.scale (-β) (subInProof_104 hn' (B.grpOver ((elimInProof_8.linearMapIff g y).step β))) ≤ _
    rw [FiniteMassSubmoduleSystem.ClosedAppSubAppData.stepEqApp, hsetImpl β]
    exact (a.valuationIffComap g (hmem β) hℓ₁).mpr (l₁.1 ⟨β, rfl⟩)
  · have hupImpl : (v₁.realizeFiltration y).pt.1 ≤ a.app g⁻¹ (v₂.realizeFiltration (elimInProof_8.linearMapIff g y)).pt.1 := by
      apply l₁.2
      rintro _ ⟨β, rfl⟩
      change B.T.scale (-β) (subInProof_104 hn (B.grpOver (y.step β))) ≤ _
      rw [← a.appEqS g (hmem β)]
      apply (a.valuationIffComap g⁻¹ (a.mem g _ (hmem β)) hℓ₂).mpr
      rw [← hsetImpl β]
      have hβ := l₂.1 ⟨β, rfl⟩
      change B.T.scale (-β) (subInProof_104 hn' (B.grpOver ((elimInProof_8.linearMapIff g y).step β))) ≤ _ at hβ
      rwa [FiniteMassSubmoduleSystem.ClosedAppSubAppData.stepEqApp] at hβ
    have e := (a.valuationIffComap g hℓ₁ (a.mem g⁻¹ _ hℓ₂)).mpr hupImpl
    rwa [a.appEqS_2 g hℓ₂] at e

theorem hnAppEq (hEqInProof_34 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ),
      a.app g (B.grpOver S) = B.grpOver ((elimInProof_8.hom g).app κ S))
    (g : Γ) (n : B.T.toLatticeSystem.X) (z : M.F) : a.shiftBoundSubtype g (mvPolynomialEqLam B n z) = mvPolynomialEqLam B (a.shiftBoundSubtype g n) (elimInProof_8.linearMapIff g z) := by
  by_cases hn : ElimInrCondition B.T n.pt.1
  · have hn' : ElimInrCondition B.T (a.shiftBoundSubtype g n).pt.1 := appInProof_6 a g hn
    rw [unfoldDifPosEq hn, unfoldDifPosEq hn']
    have hfil : Isometry (elimInProof_8.linearMapIff g) := FiniteMassSubmoduleSystem.isometryCone (elimInProof_8.hom g) (elimInProof_8.logLeNatAbs g Unit)
    have hallImpl : (fun y => algebraicIndependentEqZero hn' ((B.isTranscendenceBasisInProof (a.shiftBoundSubtype g n).pt.1 hn').surjectiveIffValuation.realizeFiltration (elimInProof_8.linearMapIff g y))) =
        fun y => a.shiftBoundSubtype g (algebraicIndependentEqZero hn ((B.isTranscendenceBasisInProof n.pt.1 hn).surjectiveIffValuation.realizeFiltration y)) :=
      Continuous.ext_on L2Filtration.dense_finiteRange
        ((algebraicIndependentEqZero hn').continuous.comp ((B.isTranscendenceBasisInProof (a.shiftBoundSubtype g n).pt.1 hn').surjectiveIffValuation.continuous_realizeFiltration.comp hfil.continuous))
        ((a.isometryInProof_3 g).continuous.comp ((algebraicIndependentEqZero hn).continuous.comp (B.isTranscendenceBasisInProof n.pt.1 hn).surjectiveIffValuation.continuous_realizeFiltration))
        (fun y hy => hnIdentity B a elimInProof_8 hEqInProof_34 g hn hn' y hy)
    unfold GeometryPlace.isUnitIffEval
    rw [unfoldDenseUnivEq elimInProof_8 g z]
    exact (congrFun hallImpl z.shiftByNegFirstMoment).symm
  · have hn' : ¬ ElimInrCondition B.T (a.shiftBoundSubtype g n).pt.1 := fun h' =>
      hn (appInProof_5 a g (B.T.L_le_C Unit n.pt.2) h')
    unfold mvPolynomialEqLam
    rw [dif_neg hn, dif_neg hn']

end Block

end ArtinLSeries.PlaceApproximation
