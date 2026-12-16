module

public import P.PrimeDigitModels.DigitModelConstruction.PrimeDigitModel

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.OrderDualCondition

import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory (valueEqZero_183)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (toLinearMapOnePoint moveIdentity_2 submoduleSize_10 subgroupZMod_18 finsuppLcomapDomain zModIdentity_18)
export _root_.ArithmeticProofFramework.ResidueGeometry (zMod_14)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory

open RadialMetricAction

variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all : ℕ ↪ ℕ := Function.Embedding.refl ℕ

def supportEqAlgebraMap (g : eventuallyFixingGL p) : mixedRenamingGroup := stableGLToRenaming p all g

theorem locEqAll (g : eventuallyFixingGL p) (d : FpSpace p) : moveVar (supportEqAlgebraMap g) (linearForm p all d) = linearForm p all (g.1 d) :=
  matrixZModIdentity_2 all hp.out.two_le g d

theorem dMemSubmodule {d : FpSpace p} (h : IsSupportedBelow p i d) : d ∈ Submodule.span (ZMod p)
    (e p '' Set.Iio i) := by
  rw [← Finsupp.sum_single d]
  refine Submodule.sum_mem _ fun l hl => ?_
  rw [← mul_one (d l), ← smul_eq_mul, ← Finsupp.smul_single]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, Finset.mem_range.1 (h hl), rfl⟩)

theorem zModSubmodule {g : eventuallyFixingGL p} (hg : stableGL.ActsBelow (R := ZMod p) g i) {d : FpSpace p}
    (h : IsSupportedBelow p i d) : IsSupportedBelow p i (g.1 d) := by
  exact DupNamespaceIsDenseTheory.sumSingleMapFinsuppSum hg h

structure SupportMonomialCondition (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m

theorem SupportMonomialCondition.nonempty_of_isPushforward (i : ℕ) (u u' : ℕ ↪ ℕ) : Nonempty (SupportMonomialCondition i u u') := by
  induction i with
  | zero => exact ⟨⟨1, Eventually.of_forall fun _ => rfl, fun m hm => absurd hm
      (Nat.not_lt_zero m)⟩⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨⟨Equiv.swap (c.σ (u i)) (u' i) * c.σ, ?_, fun m hm => ?_⟩⟩
    · filter_upwards [c.fin, eventually_gt_atTop (c.σ (u i)), eventually_gt_atTop (u' i)]
        with n hn h₁ h₂
      rw [Equiv.Perm.mul_apply, hn, Equiv.swap_apply_of_ne_of_ne h₁.ne' h₂.ne']
    rw [Equiv.Perm.mul_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · rw [c.eq m hm]
      refine Equiv.swap_apply_of_ne_of_ne (fun he => hm.ne ?_) (fun he => hm.ne (u'.injective he))
      rw [← c.eq m hm] at he
      exact u.injective (c.σ.injective he)
    · exact Equiv.swap_apply_left _ _

def SupportMonomialCondition.existsCastSubmatrix (c : SupportMonomialCondition i u u') (p : ℕ) [Fact p.Prime] : eventuallyFixingGL p := subgroupZMod_18 c.σ c.fin

private theorem SupportMonomialCondition.finsuppIdentity_70 (c : SupportMonomialCondition i u u') (v : FpSpace p) :
    (c.existsCastSubmatrix p).1 v = Finsupp.mapDomain c.σ v := by
  simp [SupportMonomialCondition.existsCastSubmatrix, subgroupZMod_18, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

theorem SupportMonomialCondition.subgroupZModZModEq (c : SupportMonomialCondition i u u') (n : ℕ) : (c.existsCastSubmatrix p).1 (e p n) = e p (c.σ n) := by
  rw [c.finsuppIdentity_70]
  exact Finsupp.mapDomain_single

theorem SupportMonomialCondition.zModIdentity_102 (c : SupportMonomialCondition i u u') {d : FpSpace p} (h : IsSupportedBelow p i d) : (c.existsCastSubmatrix p).1
    (zMod_14 u d) = zMod_14 u' d := by
  rw [c.finsuppIdentity_70]
  simp only [zMod_14, Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr fun m hm => c.eq m (Finset.mem_range.1 (h hm))

private theorem zModEq_3 (v : ℕ ↪ ℕ) (φ : FpDual p) (m : ℕ) : finsuppLcomapDomain v φ (e p (v m)) = φ (e p m) := by
  simpa [zMod_14, e] using zModIdentity_18 v φ (e p m)

theorem valueEqZero_430 {φ : FpDual p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n : ℕ}
    (hn : ∀ m < i, u m ≠ n) :
    finsuppLcomapDomain u φ (e p n) = 0 := by
  by_cases hr : ∃ m, u m = n
  · obtain ⟨m, rfl⟩ := hr
    rw [zModEq_3]; exact h m (not_lt.1 fun hm => hn m hm rfl)
  · exact valueEqZero_183 φ hr

theorem SupportMonomialCondition.surjectiveUsiEq (c : SupportMonomialCondition i u u') {φ : FpDual p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    toLinearMapOnePoint (c.existsCastSubmatrix p) (finsuppLcomapDomain u φ) = finsuppLcomapDomain u' φ := by
  refine Finsupp.basisSingleOne.ext fun n => ?_
  simp only [Finsupp.coe_basisSingleOne, toLinearMapOnePoint, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply]
  have hs : (c.existsCastSubmatrix p).1.symm (Finsupp.single n 1) = e p (c.σ.symm n) := by
    rw [LinearEquiv.symm_apply_eq, c.subgroupZModZModEq, Equiv.apply_symm_apply]; rfl
  rw [hs]
  show finsuppLcomapDomain u φ (e p (c.σ.symm n)) = finsuppLcomapDomain u' φ (e p n)
  by_cases hr : ∃ m < i, u' m = n
  · obtain ⟨m, hm, rfl⟩ := hr
    rw [← c.eq m hm, Equiv.symm_apply_apply, zModEq_3, c.eq m hm, zModEq_3]
  · push Not at hr
    rw [valueEqZero_430 h fun m hm he => hr m hm (by rw [← c.eq m hm, he, Equiv.apply_symm_apply]),
      valueEqZero_430 h hr]

omit hp in
theorem injectiveGt_2 : Function.Injective (coordIndex p) := by
  intro a b hab
  simpa [coordIndex] using congrArg Prod.snd hab

theorem valuationBoundIffCoord (S : Finset ℕ) (ω ω' : MixedSampleSpace) :
    coordinatePartition (S.image (coordIndex p)) ω ω' ↔ ∀ l ∈ S, coordVar p l ω = coordVar p l ω' := by
  rw [ElimCondition.valuationBoundIff, Finset.forall_mem_image]
  exact forall₂_congr fun l _ => DupNamespaceIsDenseTheory.coordIff.symm

private theorem SupportMonomialCondition.coordIdentity_11 (c : SupportMonomialCondition i u u') (l : ℕ) (ω : MixedSampleSpace) :
    coordVar p l ((supportEqAlgebraMap (c.existsCastSubmatrix p)).1.symm ω) = coordVar p (c.σ l) ω := by
  have hf := congrFun (locEqAll (c.existsCastSubmatrix p) (e p l)) ω
  rw [c.subgroupZModZModEq] at hf
  simpa [moveVar, e, finsuppEqCoord] using hf

theorem SupportMonomialCondition.valuationBoundIdentity (c : SupportMonomialCondition i u u') (S : Finset ℕ) :
    (coordinatePartition (S.image (coordIndex p))).move (supportEqAlgebraMap (c.existsCastSubmatrix p)).1 = coordinatePartition ((S.image c.σ).image (coordIndex p)) := by
  ext ω ω'
  rw [ElimCondition.elimInrIff, valuationBoundIffCoord, valuationBoundIffCoord, Finset.forall_mem_image]
  simp only [c.coordIdentity_11 (p := p)]

theorem SupportMonomialCondition.imageIdentity_2 (c : SupportMonomialCondition i u u') (S : Finset ℕ) :
    (outsidePartition (S.image (coordIndex p))).move (supportEqAlgebraMap (c.existsCastSubmatrix p)).1 = outsidePartition ((S.image c.σ).image (coordIndex p)) := by
  obtain ⟨N, hN⟩ := (stableGL.atTopSubgroup (c.existsCastSubmatrix p)).exists
  have hT : ∀ (ω : MixedSampleSpace) n, (∀ l ∈ Finset.range N, coordIndex p l ≠ n) → (supportEqAlgebraMap (c.existsCastSubmatrix p)).1.symm ω n = ω n :=
    fun ω n hn => by
      have hx := ElimCondition.iffElimCondition.1 ((renamingMatrixZMod all hp.out.two_le hN).1 ((supportEqAlgebraMap (c.existsCastSubmatrix p)).1.symm ω)) n
        (by simp only [coordIndices, Finset.mem_image, not_exists, not_and]; exact fun l hl => hn l hl)
      simpa [supportEqAlgebraMap] using hx.symm
  ext ω ω'
  rw [ElimCondition.elimInrIff, ElimCondition.iffElimCondition, ElimCondition.iffElimCondition]
  constructor <;> intro hw n hn <;> by_cases hr : ∃ l, coordIndex p l = n
  · obtain ⟨l, rfl⟩ := hr
    have e₁ := c.coordIdentity_11 (p := p) (c.σ.symm l) ω
    have e₂ := c.coordIdentity_11 (p := p) (c.σ.symm l) ω'
    rw [Equiv.apply_symm_apply] at e₁ e₂
    rw [← DupNamespaceIsDenseTheory.coordIff, ← e₁, ← e₂, DupNamespaceIsDenseTheory.coordIff]
    refine hw _ fun hm => hn (Finset.mem_image.2
        ⟨l, Finset.mem_image.2 ⟨_, ?_, Equiv.apply_symm_apply _ _⟩, rfl⟩)
    obtain ⟨y, hy, hyeImpl⟩ := Finset.mem_image.1 hm
    rwa [← injectiveGt_2 hyeImpl]
  · push Not at hr
    rw [← hT ω n fun l _ => hr l, ← hT ω' n fun l _ => hr l]
    exact hw n (by simp [hr])
  · obtain ⟨l, rfl⟩ := hr
    rw [← DupNamespaceIsDenseTheory.coordIff, c.coordIdentity_11 (p := p), c.coordIdentity_11 (p := p), DupNamespaceIsDenseTheory.coordIff]
    refine hw _ fun hm => hn ?_
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hm
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [c.σ.injective (injectiveGt_2 hxe)] at hy
    exact Finset.mem_image.2 ⟨l, hy, rfl⟩
  · push Not at hr
    rw [hT ω n fun l _ => hr l, hT ω' n fun l _ => hr l]
    exact hw n (by simp [hr])

theorem SupportMonomialCondition.move (c : SupportMonomialCondition i u u') : (coordinatePartition (coordIndices p u i)).move (supportEqAlgebraMap (c.existsCastSubmatrix p)).1 = coordinatePartition
    (coordIndices p u' i) ∧
    (outsidePartition (coordIndices p u i)).move (supportEqAlgebraMap (c.existsCastSubmatrix p)).1 = outsidePartition (coordIndices p u' i) := by
  have hn : ∀ v : ℕ ↪ ℕ, coordIndices p v i = ((Finset.range i).image v).image (coordIndex p) := fun v => by
    rw [Finset.image_image]; rfl
  have hσ : ((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 (Finset.mem_coe.1 hm))
  rw [hn u, hn u', ← hσ]
  exact ⟨c.valuationBoundIdentity (p := p) _, c.imageIdentity_2 (p := p) _⟩

omit hp in
theorem disjointInProof (h : Disjoint (Set.range u) (Set.range u')) : Disjoint (coordIndices p u i)
    (coordIndices p u' i) := by
  rw [Finset.disjoint_left]
  intro n hn hn'
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, he⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', injectiveGt_2 he⟩

theorem linearIndependentUniqueIffLinear (ι : ℕ ↪ ℕ) {d : FpSpace p} (hd : d ≠ 0) : IsUniformLocal (linearForm p ι d) := by
  exact DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear hd

theorem dependsOnSubmoduleZMod_2 (ι : ℕ ↪ ℕ) (φ : FpDual p) : DependsOn (kerFormValues ι i φ)
    (coordIndices p ι i : Set MixedAlphabetIndex) := by
  intro ω ω' hw
  funext d
  show linearForm p ι d.1 ω = linearForm p ι d.1 ω'
  refine DupNamespaceIsDenseTheory.finsuppSumCongrEq fun l hl => ?_
  rw [DupNamespaceIsDenseTheory.coordIff]
  exact hw _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, d.2.1 hl, rfl⟩))

private theorem valuationBoundEqBot (I : Finset MixedAlphabetIndex) : coordinatePartition I ⊓ outsidePartition I = ⊥ := by
  refine eq_bot_iff.2 fun ω ω' hw => ?_
  rw [Setoid.inf_iff_and, ElimCondition.valuationBoundIff, ElimCondition.iffElimCondition] at hw
  funext n
  by_cases hn : n ∈ I
  exacts [hw.1 n hn, hw.2 n hn]

private theorem valuationBoundEqY {Y : SamplePartition MixedAlphabetIndex} {I : Finset MixedAlphabetIndex}
    (hY : SamplePartition.IsSupportedOn Y I) : Y ⊓ outsidePartition I ⊔ coordinatePartition I = Y := by
  classical
  refine le_antisymm (sup_le inf_le_left hY) fun ω ω' hw => ?_
  let dimInProof_29 : SampleSpace MixedAlphabetIndex := fun n => if n ∈ I then ω' n else ω n
  have h₁ : coordinatePartition I dimInProof_29 ω' := ElimCondition.valuationBoundIff.2 fun n hn => by simp [dimInProof_29, hn]
  have h₃ : (Y ⊓ outsidePartition I) ω dimInProof_29 := Setoid.inf_iff_and.2
    ⟨Y.iseqv.trans hw (Y.iseqv.symm (hY h₁)), ElimCondition.iffElimCondition.2 fun n hn => by simp [dimInProof_29, hn]⟩
  exact (Y ⊓ outsidePartition I ⊔ coordinatePartition I).iseqv.trans (le_sup_left (b := coordinatePartition I) h₃)
      (le_sup_right (a := Y ⊓ outsidePartition I) h₁)

private theorem liftIdentity_18 {Y : SamplePartition MixedAlphabetIndex} {I : Finset MixedAlphabetIndex} (hY : SamplePartition.IsSupportedOn Y I) :
    PartitionPath.lift ((1 : NNReal) : ℝ) I (PartitionPath.negativeStep Y I) = PartitionPath.F Y := by
  funext t
  simp only [PartitionPath.lift, PartitionPath.restrict, PartitionPath.negativeStep, PartitionPath.F, NNReal.coe_one]
  rcases le_or_gt t 0 with h₀ | h₀
  · simp only [h₀, (by linarith : t - 1 ≤ -1), ↓reduceIte, bot_sup_eq, valuationBoundEqBot]
  rcases le_or_gt t 1 with h₁ | h₁
  · simp only [not_le.2 h₀, h₁, not_le.2 (by linarith : -1 < t - 1), (by linarith : t - 1 ≤ 0),
      ↓reduceIte, valuationBoundEqY hY]
  · simp only [not_le.2 h₀, not_le.2 h₁, not_le.2 (by linarith : -1 < t - 1),
      not_le.2 (by linarith : 0 < t - 1), ↓reduceIte, top_sup_eq]

theorem submoduleConditionIdentity_2 {K : Type} [Field K] {W : GaussianGeometry K} {Y : SamplePartition MixedAlphabetIndex} {I : Finset MixedAlphabetIndex} (h : Y.IsSupportedOn I) :
    W.F (.negativeStep Y I) = W.F (.F Y) ⊞₂ negCoordinateFiltration W I := by
  have hx := PartitionPath.submoduleCondition_2 h
  have hl := W.lift 1 I _ hx
  rw [liftIdentity_18 h, one_smul] at hl
  have hk : L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) (W.F (PartitionPath.negativeStep Y I)) := fun a =>
    submoduleSize_10 (FiniteMassSubmoduleSystem.aMembership_7 (SubmoduleSystem.GeneratedBy.gen ⟨_, a, ⟨I, hx⟩, hx, rfl⟩))
  rw [hl, RadialMetricAction.boxMidIdentityEq (W.F (PartitionPath.F (coordinatePartition I)))]
  exact ((submoduleSize_3 I).xIdentity_4 hk).symm

variable {W : ResidueGaussianGeometry p} (D : PrimeDigitModel W)

theorem allIdentity {d : FpSpace p} (hd : d ≠ 0) : (D.B all).F 1 d = entropyFiltration W (linearForm p all d) := by
  rw [D.link all 1 d DupNamespaceIsDenseTheory.constIndicatorBase hd, D.one _ (DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear hd)]

theorem allIdentity_3 (g : eventuallyFixingGL p) {d : FpSpace p} (hd : d ≠ 0) : supportEqAlgebraMap g • (D.B all).F 1 d =
    (D.B all).F 1 (g.1 d) := by
  have hgd : g.1 d ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hd
  rw [allIdentity D hd, allIdentity D hgd, locIdentity _ (DupNamespaceIsDenseTheory.locInProof_8 d), locEqAll]

private theorem zModFinsupp {g : eventuallyFixingGL p} (hg : stableGL.ActsBelow (R := ZMod p) g i) {d : FpSpace p} (hd : IsSupportedBelow p i d) :
    IsSupportedBelow p i (g.1.symm d) := by
  let M := Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range i) : Set ℕ)
  have hM : ∀ v : FpSpace p, v ∈ M ↔ IsSupportedBelow p i v := fun v => by
      rw [Finsupp.mem_supported, Finset.coe_subset]; rfl
  have : Module.Finite (ZMod p) M := Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  let f : M →ₗ[ZMod p] M := g.1.toLinearMap.restrict fun v hvImpl => (hM _).2 (zModSubmodule hg ((hM v).1 hvImpl))
  obtain ⟨⟨w, hw⟩, hfw⟩ := (LinearMap.injective_iff_surjective.1 fun a b hab =>
    Subtype.ext (g.1.injective (congrArg Subtype.val hab)) : Function.Surjective f) ⟨d, (hM d).2 hd⟩
  rw [← show g.1 w = d from congrArg Subtype.val hfw, LinearEquiv.symm_apply_apply]
  exact (hM w).1 hw

theorem allIdentity_2 (g : eventuallyFixingGL p) {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) :
    supportEqAlgebraMap g • (D.B all).H 1 φ = (D.B all).H 1 (toLinearMapOnePoint g φ) := by
  obtain ⟨i, hi⟩ := eventually_atTop.1 (hφ.2.and (stableGL.atTopSubgroup g))
  have hg : stableGL.ActsBelow g i := (hi i le_rfl).2
  have hInjectiveEqMvPolynomial : ∀ l, i ≤ l → φ (e p l) = 0 := fun l hl => (hi l hl).1
  have hAddBound_29 : ∀ v, toLinearMapOnePoint g φ v = φ (g.1.symm v) := fun _ => rfl
  have hIseqv : ∀ l, i ≤ l → toLinearMapOnePoint g φ (e p l) = 0 := fun l hl => by
    have he : g.1.symm (e p l) = e p l := by rw [LinearEquiv.symm_apply_eq]; exact (hg.1 l hl).symm
    rw [hAddBound_29, he]; exact hInjectiveEqMvPolynomial l hl
  have hform : ∀ (ω : MixedSampleSpace) (d : FpSpace p), linearForm p all d ((supportEqAlgebraMap g).1.symm ω) = linearForm p all (g.1 d) ω :=
    fun ω d => congrFun (locEqAll g d) ω
  rw [D.H_one all φ i hInjectiveEqMvPolynomial hφ.1, D.H_one all (toLinearMapOnePoint g φ) i hIseqv (hφ.toLinearMapOnePoint g).1, isometrySmulLipschitzWithEq,
    DupNamespaceIsDenseTheory.oneSmulEq (g := supportEqAlgebraMap g) (renamingMatrixZMod all hp.out.two_le hg), locIdentity _
        ⟨_, dependsOnSubmoduleZMod_2 all φ⟩]
  congr 1
  refine leAntisymmSetoidBoundEq (fun ω ω' hw => ?_) (fun ω ω' hw => ?_) <;> funext d
  · have hd : IsSupportedBelow p i (g.1 d) ∧ toLinearMapOnePoint g φ (g.1 d) = 0 :=
      ⟨zModSubmodule hg d.2.1, by rw [hAddBound_29, LinearEquiv.symm_apply_apply]; exact d.2.2⟩
    show linearForm p _ d.1 _ = linearForm p _ d.1 _
    rw [hform, hform]
    exact congrFun hw ⟨_, hd⟩
  · have hd : IsSupportedBelow p i (g.1.symm d) ∧ φ (g.1.symm d) = 0 :=
      ⟨zModFinsupp hg d.2.1, by rw [← hAddBound_29]; exact d.2.2⟩
    have hw' := congrFun hw ⟨_, hd⟩
    simp only [moveVar, Function.comp_apply, kerFormValues, hform, LinearEquiv.apply_symm_apply] at hw'
    exact hw'

structure FilterLocalRangeImageAllEventually (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  filterLocal : ∃ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn (coordIndices p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : SupportMonomialCondition i u u'), supportEqAlgebraMap (c.existsCastSubmatrix p) • y u = y u'

theorem FilterLocalRangeImageAllEventually.rangeImageIdentity_2 {y : (ℕ ↪ ℕ) → W.M.F} (h : FilterLocalRangeImageAllEventually i y) (u : ℕ ↪ ℕ) :
    ∃ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn (coordIndices p u i) ∧ W.F x = y u := by
  obtain ⟨x, hx, hxy⟩ := h.filterLocal
  obtain ⟨c⟩ := SupportMonomialCondition.nonempty_of_isPushforward i all u
  obtain ⟨hf, ho⟩ := c.move (p := p)
  refine ⟨PartitionPath.move (supportEqAlgebraMap (c.existsCastSubmatrix p)).1 x, hx.move hf ho, ?_⟩
  rw [← moveIdentity_2 _ ⟨_, hx⟩, hxy, h.carry]

theorem allGt_2 {d : FpSpace p} (hd : d ≠ 0) : ∀ᶠ i in atTop, FilterLocalRangeImageAllEventually i fun u => (D.B all).F 1
    (zMod_14 u d) := by
  filter_upwards [eventually_gt_atTop (d.support.sup id)] with i hi
  have hdi : IsSupportedBelow p i d := fun l hl => Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hi)
  have hupImpl : ∀ u : ℕ ↪ ℕ, zMod_14 u d ≠ 0 := fun u h0 =>
    hd (Finsupp.mapDomain_injective u.injective (h0.trans Finsupp.mapDomain_zero.symm))
  refine ⟨⟨PartitionPath.F (Setoid.ker (linearForm p all d)), PartitionPath.zeroLeOneMove fun ω ω' hw => ?_, ?_⟩,
      fun u u' c => ?_⟩
  · exact DupNamespaceIsDenseTheory.finsuppSumCongrEq fun l hl =>
      DupNamespaceIsDenseTheory.coordIff.2 (ElimCondition.valuationBoundIff.1 hw _ (Finset.mem_image.2 ⟨l, hdi hl, rfl⟩))
  · rw [show zMod_14 all d = d from Finsupp.mapDomain_id, allIdentity D hd]; rfl
  · rw [allIdentity_3 D _ (hupImpl u), c.zModIdentity_102 hdi]

theorem allGt {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) : ∀ᶠ i in atTop, FilterLocalRangeImageAllEventually i fun u =>
    (D.B all).H 1 (finsuppLcomapDomain u φ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop N] with i hi
  have hInjectiveEqMvPolynomial : ∀ l, i ≤ l → φ (e p l) = 0 := fun l hl => hN l (hi.trans hl)
  have hdiscInProof_2 : SamplePartition.IsSupportedOn (Setoid.ker (kerFormValues all i φ)) (coordIndices p all i) :=
    fun ω ω' hw => dependsOnSubmoduleZMod_2 all φ fun n hn => ElimCondition.valuationBoundIff.1 hw n hn
  have hidImpl : finsuppLcomapDomain all φ = φ := Finsupp.basisSingleOne.ext fun n => by
    simp only [Finsupp.coe_basisSingleOne]; exact zModEq_3 all φ n
  refine ⟨⟨PartitionPath.negativeStep (Setoid.ker (kerFormValues all i φ)) (coordIndices p all i), PartitionPath.submoduleCondition_2 hdiscInProof_2, ?_⟩,
      fun u u' c => ?_⟩
  · rw [hidImpl, D.H_one all φ i hInjectiveEqMvPolynomial hφ.1]
    exact submoduleConditionIdentity_2 hdiscInProof_2
  · rw [allIdentity_2 D _ (hφ.finsuppLcomapDomain u), c.surjectiveUsiEq hInjectiveEqMvPolynomial]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
