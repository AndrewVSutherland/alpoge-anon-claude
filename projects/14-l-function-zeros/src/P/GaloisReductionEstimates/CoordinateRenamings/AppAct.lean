module
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.AtTopHQCondition
public import P.GaloisReductionEstimates.CoordinateRenamings.SizeCarrierEqN
public import P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.GaussianModelRealization.PartitionPaths.BlockCopies
public import P.Framework.SubmoduleSystems.FiniteMassSystems.SubRange
public import P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open ArtinLSeries.PlaceApproximation.ComapRelInfIffAndTheory

variable {K : Type} [Field K] (W : GaussianGeometry K)

def SubmoduleSystemCondition (I : Finset MixedAlphabetIndex) {κ : Type} [Fintype κ] (S : W.M.Sub κ) : Prop :=
  SubmoduleSystem.GeneratedBy {U | ∃ (x : PartitionPath MixedAlphabetIndex) (a : ℝ), x.IsFiltrationOn I ∧ U = (W.F x).step a} κ S

def SubCondition_6 : Prop :=
  ∀ (κ : Type) [Fintype κ] (S : W.M.Sub κ), ∀ ε > 0, ∃ S', W.IsStepGenerated S' ∧ RealValuedLattice.rankDistance S S' < ε

theorem unfoldInProof_29 {I J : Finset MixedAlphabetIndex} (hIJ : I ⊆ J) {κ : Type} [Fintype κ] {S : W.M.Sub κ}
    (hS : SubmoduleSystemCondition W I S) : SubmoduleSystemCondition W J S := by
  unfold SubmoduleSystemCondition at hS ⊢
  refine memRestrictTotalDegree ?_ hS
  rintro _ ⟨x, a, hx, hU⟩
  exact ⟨x, a, hx.elimConditionMonoFinite hIJ, hU⟩

theorem existsBothSub {κ : Type} [Fintype κ] {S : W.M.Sub κ} (hS : W.IsStepGenerated S) : ∃ I, SubmoduleSystemCondition W I S := by
  unfold GaussianGeometry.IsStepGenerated at hS
  induction hS with
  | gen hU =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := hU
    exact ⟨I, SubmoduleSystem.GeneratedBy.gen ⟨x, a, hx, rfl⟩⟩
  | bot ι => exact ⟨∅, SubmoduleSystem.GeneratedBy.bot ι⟩
  | inf _ _ hIhy ihBImpl =>
    obtain ⟨I, hA⟩ := hIhy
    obtain ⟨J, hB⟩ := ihBImpl
    exact ⟨I ∪ J, SubmoduleSystem.GeneratedBy.inf (unfoldInProof_29 W Finset.subset_union_left hA)
      (unfoldInProof_29 W Finset.subset_union_right hB)⟩
  | sup _ _ hIhy ihBImpl =>
    obtain ⟨I, hA⟩ := hIhy
    obtain ⟨J, hB⟩ := ihBImpl
    exact ⟨I ∪ J, SubmoduleSystem.GeneratedBy.sup (unfoldInProof_29 W Finset.subset_union_left hA)
      (unfoldInProof_29 W Finset.subset_union_right hB)⟩
  | map t _ ih =>
    obtain ⟨I, hA⟩ := ih
    exact ⟨I, SubmoduleSystem.GeneratedBy.map t hA⟩
  | comap t _ ih =>
    obtain ⟨I, hA⟩ := ih
    exact ⟨I, SubmoduleSystem.GeneratedBy.comap t hA⟩

theorem actApp_7 {I : Finset MixedAlphabetIndex} {g : renamingGroup MixedAlphabetIndex} (hg : Renaming g.1 I) {κ : Type} [Fintype κ]
    {S : W.M.Sub κ} (hS : SubmoduleSystemCondition W I S) : SubmoduleSystemCondition W I ((W.act.hom g).app κ S) := by
  unfold SubmoduleSystemCondition at hS ⊢
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [W.act_step_eq_step_move g x a ⟨I, hx⟩]
    exact SubmoduleSystem.GeneratedBy.gen ⟨x.move g.1, a, hx.move (Renaming.valuationBoundIdentity hg).1 (Renaming.valuationBoundIdentity hg).2, rfl⟩
  | bot ι => rw [BotHomClass.map_bot]; exact SubmoduleSystem.GeneratedBy.bot ι
  | inf _ _ hIhy ihBImpl => rw [InfHomClass.map_inf]; exact SubmoduleSystem.GeneratedBy.inf hIhy ihBImpl
  | sup _ _ hIhy ihBImpl => rw [SupHomClass.map_sup]; exact SubmoduleSystem.GeneratedBy.sup hIhy ihBImpl
  | map t _ ih => rw [(W.act.hom g).app_map]; exact SubmoduleSystem.GeneratedBy.map t ih
  | comap t _ ih => rw [(W.act.hom g).app_comap]; exact SubmoduleSystem.GeneratedBy.comap t ih

abbrev ArtinLSeriesCarrier_4 : Type := {p : PartitionPath MixedAlphabetIndex × ℝ // p.1.IsFinitelySupportedFiltration}

def subInProof_40 (o : Option ArtinLSeriesCarrier_4) : W.M.Sub Unit := o.elim ⊤ fun p => (W.F p.1.1).step p.1.2

def subInProof_184 (o : Option ArtinLSeriesCarrier_4) : W.M.Sub Unit := o.elim ⊤ fun p => (W.F (p.1.1.mvPolynomialIffAeval_2 0)).step p.1.2

theorem actIdentity_16 {ι : Type} [Finite ι] (a : ι → Option ArtinLSeriesCarrier_4) :
    ∃ s : renamingGroup MixedAlphabetIndex, ∀ i, subInProof_184 W (a i) = (W.act.hom s).app Unit (subInProof_40 W (a i)) := by
  obtain ⟨I, hI⟩ := PartitionPath.polynomialNeNum (fun i => (a i).elim PartitionPath.zero fun p => p.1.1) (fun i => by
    show ((a i).elim PartitionPath.zero fun p => p.1.1).IsFinitelySupportedFiltration
    cases a i with
    | none => exact ⟨∅, PartitionPath.aevalIff_6⟩
    | some p => exact p.2)
  obtain ⟨σ, s, -, hs, hσ, -⟩ := sizeCarrierEqN I
  refine ⟨s, fun i => ?_⟩
  have hx : ((a i).elim PartitionPath.zero fun p => p.1.1).IsFiltrationOn I := hI i
  revert hx
  cases a i with
  | none =>
    intro _
    show (⊤ : W.M.Sub Unit) = (W.act.hom s).app Unit ⊤
    exact (TopHomClass.map_top _).symm
  | some p =>
    intro hx
    change p.1.1.IsFiltrationOn I at hx
    show (W.F (p.1.1.mvPolynomialIffAeval_2 0)).step p.1.2 = (W.act.hom s).app Unit ((W.F p.1.1).step p.1.2)
    rw [W.act_step_eq_step_move s p.1.1 p.1.2 p.2, moveIdentity_27 hx hs hσ]

theorem submoduleSystemSub_33 {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option ArtinLSeriesCarrier_4) (t : Matrix κ ι K) :
    FiniteMassSubmoduleSystem.rank (M := W.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (subInProof_40 W (a i))) =
      FiniteMassSubmoduleSystem.rank (M := W.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (subInProof_184 W (a i))) := by
  obtain ⟨s, hs⟩ := actIdentity_16 W a
  have hk : FiniteMassSubmoduleSystem.SubAppCondition (W.act.hom s) := fun ι _ S => W.rank_act s ι S
  have e : (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (subInProof_184 W (a i)) : W.M.Sub κ) =
      (W.act.hom s).app κ (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (subInProof_40 W (a i))) := by
    rw [hk.appIdentity_7]
    refine iSup_congr fun i => ?_
    rw [hs i]
    exact ((W.act.hom s).app_map _ _).symm
  rw [e, W.rank_act]

theorem leAntisymmLeOfForallPosLeAddEq {κ : Type} [Fintype κ] {f f' : W.M.Sub κ → W.M.Sub κ}
    (hf : ∀ a b, RealValuedLattice.rankDistance (f a) (f b) = RealValuedLattice.rankDistance a b) (hf' : ∀ a b, RealValuedLattice.rankDistance (f' a) (f' b) = RealValuedLattice.rankDistance a b)
    {D : Set (W.M.Sub κ)} (hD : ∀ a, ∀ ε > 0, ∃ b ∈ D, RealValuedLattice.rankDistance a b < ε) (h : ∀ b ∈ D, f b = f' b)
    (a : W.M.Sub κ) : f a = f' a := by
  refine RealValuedLattice.aEqB_5 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (RealValuedLattice.valueNonneg_8 _ _))
  obtain ⟨b, hb, hab⟩ := hD a (ε / 2) (half_pos hε)
  calc RealValuedLattice.rankDistance (f a) (f' a) ≤ RealValuedLattice.rankDistance (f a) (f b) + RealValuedLattice.rankDistance (f b) (f' a) := RealValuedLattice.relBound_4 _ _ _
    _ = RealValuedLattice.rankDistance a b + RealValuedLattice.rankDistance a b := by rw [hf, h b hb, hf', RealValuedLattice.supCommInfCommEq b a]
    _ < 0 + ε := by linarith

theorem appEqAct_3 (χ : W.M.toSubmoduleSystem.Hom W.M.toSubmoduleSystem)
    (hχ : ∀ (I : Finset MixedAlphabetIndex) (s : renamingGroup MixedAlphabetIndex) (σ : Equiv.Perm MixedAlphabetIndex),
      (∀ (ω : SampleSpace MixedAlphabetIndex) (n : MixedAlphabetIndex), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = MixedAlphabetIndex.supIdentity 0 n) →
      ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), SubmoduleSystemCondition W I S → χ.app κ S = (W.act.hom s).app κ S)
    (g : renamingGroup MixedAlphabetIndex) {κ : Type} [Fintype κ] {S : W.M.Sub κ} (hS : W.IsStepGenerated S) :
    χ.app κ ((W.act.hom g).app κ S) = (W.act.hom (supIdentity g)).app κ (χ.app κ S) := by
  obtain ⟨I, hI⟩ := existsBothSub W hS
  obtain ⟨J, hJImpl⟩ := g.2
  obtain ⟨σ, s, -, hs, hσ, -⟩ := sizeCarrierEqN (I ∪ J)
  have hg : Renaming g.1 (I ∪ J) := hJImpl.mono Finset.subset_union_right
  have hS' : SubmoduleSystemCondition W (I ∪ J) S := unfoldInProof_29 W Finset.subset_union_left hI
  rw [hχ _ s σ hs hσ _ (actApp_7 W hg hS'), hχ _ s σ hs hσ _ hS', ← W.act.mul, ← W.act.mul,
    ← mulEqSupIdentity hg σ s hs hσ, inv_mul_cancel_right]

theorem appEqAct_2 (hd : SubCondition_6 W) :
    ∃ cp : W.M.toSubmoduleSystem.Hom W.M.toSubmoduleSystem, FiniteMassSubmoduleSystem.SubAppCondition cp ∧
      (∀ (I : Finset MixedAlphabetIndex) (s : renamingGroup MixedAlphabetIndex) (σ : Equiv.Perm MixedAlphabetIndex),
        (∀ (ω : SampleSpace MixedAlphabetIndex) (n : MixedAlphabetIndex), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = MixedAlphabetIndex.supIdentity 0 n) →
        ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), SubmoduleSystemCondition W I S → cp.app κ S = (W.act.hom s).app κ S) ∧
      ∀ (g : renamingGroup MixedAlphabetIndex) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
        cp.app κ ((W.act.hom g).app κ S) = (W.act.hom (supIdentity g)).app κ (cp.app κ S) := by
  have hgen : ∀ (ι : Type) [Fintype ι],
      RealValuedLattice.isAlgClosedIsLocalRing (L := W.M.Sub ι) {A | SubmoduleSystem.GeneratedBy (Set.range (subInProof_40 W)) ι A} = Set.univ := by
    intro ι _
    refine Set.eq_univ_of_forall fun S => ?_
    simp only [RealValuedLattice.isAlgClosedIsLocalRing, Set.mem_setOf_eq]
    intro ε hε
    obtain ⟨S', hS', hd'⟩ := hd ι S ε hε
    refine ⟨S', memRestrictTotalDegree ?_ hS', hd'⟩
    rintro _ ⟨x, a, hx, rfl⟩
    exact ⟨some ⟨(x, a), hx⟩, rfl⟩
  obtain ⟨χ, hχ, hk⟩ := FiniteMassSubmoduleSystem.subRange (M := W.M) (N := W.M) (U := subInProof_40 W) (V := subInProof_184 W)
    rfl rfl (fun a t => submoduleSystemSub_33 W a t) hgen
  have h2 : ∀ (I : Finset MixedAlphabetIndex) (s : renamingGroup MixedAlphabetIndex) (σ : Equiv.Perm MixedAlphabetIndex),
      (∀ (ω : SampleSpace MixedAlphabetIndex) (n : MixedAlphabetIndex), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = MixedAlphabetIndex.supIdentity 0 n) →
      ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), SubmoduleSystemCondition W I S → χ.app κ S = (W.act.hom s).app κ S := by
    intro I s σ hs hσ κ _ S hS
    unfold SubmoduleSystemCondition at hS
    induction hS with
    | gen hU =>
      obtain ⟨x, a, hx, rfl⟩ := hU
      have e : χ.app Unit ((W.F x).step a) = (W.F (x.mvPolynomialIffAeval_2 0)).step a := hχ (some ⟨(x, a), ⟨I, hx⟩⟩)
      rw [e, W.act_step_eq_step_move s x a ⟨I, hx⟩, moveIdentity_27 hx hs hσ]
    | bot ι => rw [BotHomClass.map_bot, BotHomClass.map_bot]
    | inf _ _ hIhy ihBImpl => rw [InfHomClass.map_inf, InfHomClass.map_inf, hIhy, ihBImpl]
    | sup _ _ hIhy ihBImpl => rw [SupHomClass.map_sup, SupHomClass.map_sup, hIhy, ihBImpl]
    | map t _ ih => rw [χ.app_map, (W.act.hom s).app_map, ih]
    | comap t _ ih => rw [χ.app_comap, (W.act.hom s).app_comap, ih]
  refine ⟨χ, hk, h2, fun g κ _ S => ?_⟩
  have hg : FiniteMassSubmoduleSystem.SubAppCondition (W.act.hom g) := fun ι _ S => W.rank_act g ι S
  have hg' : FiniteMassSubmoduleSystem.SubAppCondition (W.act.hom (supIdentity g)) := fun ι _ S => W.rank_act (supIdentity g) ι S
  exact leAntisymmLeOfForallPosLeAddEq W (f := fun S => χ.app κ ((W.act.hom g).app κ S))
    (f' := fun S => (W.act.hom (supIdentity g)).app κ (χ.app κ S))
    (fun a b => by simp only [hk.inrLeCard, hg.inrLeCard]) (fun a b => by simp only [hk.inrLeCard, hg'.inrLeCard])
    (D := {S | W.IsStepGenerated S}) (fun a ε hε => hd κ a ε hε) (fun b hb => appEqAct_3 W χ h2 g hb) S

variable {W} (hd : SubCondition_6 W)

def renameEqCoeff : W.M.toSubmoduleSystem.Hom W.M.toSubmoduleSystem := (appEqAct_2 W hd).choose

theorem artinLSeries_27 : FiniteMassSubmoduleSystem.SubAppCondition (renameEqCoeff hd) := (appEqAct_2 W hd).choose_spec.1

def coneInProof_23 (y : W.M.F) : W.M.F := FiniteMassSubmoduleSystem.mapFiltration (renameEqCoeff hd) (fun A => artinLSeries_27 hd Unit A) y

theorem coneIdentity_102 {I S₀ : Finset MixedAlphabetIndex} {σ : Equiv.Perm MixedAlphabetIndex} {s : renamingGroup MixedAlphabetIndex}
    (hs : ∀ (ω : SampleSpace MixedAlphabetIndex) (n : MixedAlphabetIndex), (s.1 ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = MixedAlphabetIndex.supIdentity 0 n)
    (hCardIdentity_4 : ∀ n ∉ S₀, σ n = n) {y : W.M.F} (hy : RenamingDisjointCondition I y) : coneInProof_23 hd y = s • y := by
  refine L2Filtration.ext (funext fun a => ?_)
  simp only [coneInProof_23, FiniteMassSubmoduleSystem.coneEqApp, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.stepEqAct]
  have hfix : ∀ (h : renamingGroup MixedAlphabetIndex) (J : Finset MixedAlphabetIndex), Renaming h.1 J → Disjoint I J →
      (W.act.hom h).app Unit (y.step a) = y.step a := fun h J hh hJImpl => by
    have e := congrArg (fun z : W.M.F => z.step a) (hy h J hh hJImpl)
    simpa only [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.stepEqAct] using e
  refine RealValuedLattice.aEqB_5 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (RealValuedLattice.valueNonneg_8 _ _))
  obtain ⟨S', hS', hZS⟩ := hd Unit (y.step a) (ε / 2) (half_pos hε)
  obtain ⟨K', hK'⟩ := existsBothSub W hS'
  obtain ⟨σ', s', S₁, hs', hσ', hS₁⟩ := sizeCarrierEqN (K' ∪ I)
  have hcp : (renameEqCoeff hd).app Unit S' = (W.act.hom s').app Unit S' :=
    (appEqAct_2 W hd).choose_spec.2.1 (K' ∪ I) s' σ' hs' hσ' S' (unfoldInProof_29 W Finset.subset_union_left hK')
  have hJImpl : Renaming (s⁻¹ * s').1 ((S₀ ∪ S₁) \ I) :=
    renamingInProof_4 hs hs' (fun n hn => (hσ' n (Finset.mem_union_right _ hn)).trans (hσ n hn).symm) hCardIdentity_4 hS₁
  have hss : (W.act.hom s').app Unit (y.step a) = (W.act.hom s).app Unit (y.step a) := by
    calc (W.act.hom s').app Unit (y.step a) = (W.act.hom (s * (s⁻¹ * s'))).app Unit (y.step a) := by
          rw [mul_inv_cancel_left]
      _ = (W.act.hom s).app Unit (y.step a) := by rw [W.act.mul, hfix _ _ hJImpl Finset.disjoint_sdiff]
  have hka : FiniteMassSubmoduleSystem.SubAppCondition (W.act.hom s') := fun ι _ S => W.rank_act s' ι S
  calc RealValuedLattice.rankDistance ((renameEqCoeff hd).app Unit (y.step a)) ((W.act.hom s).app Unit (y.step a))
      ≤ RealValuedLattice.rankDistance ((renameEqCoeff hd).app Unit (y.step a)) ((renameEqCoeff hd).app Unit S') +
        RealValuedLattice.rankDistance ((renameEqCoeff hd).app Unit S') ((W.act.hom s).app Unit (y.step a)) := RealValuedLattice.relBound_4 _ _ _
    _ = RealValuedLattice.rankDistance (y.step a) S' + RealValuedLattice.rankDistance S' (y.step a) := by
        rw [(artinLSeries_27 hd).inrLeCard, hcp, ← hss, hka.inrLeCard]
    _ < 0 + ε := by rw [RealValuedLattice.supCommInfCommEq S']; linarith

theorem coneIdentity_27 (I : Finset MixedAlphabetIndex) : ∃ g : renamingGroup MixedAlphabetIndex, ∀ y : W.M.F, RenamingDisjointCondition I y → coneInProof_23 hd y = g • y := by
  obtain ⟨σ, s, S₀, hs, hσ, hCardIdentity_4⟩ := sizeCarrierEqN I
  exact ⟨s, fun y hy => coneIdentity_102 hd hs hσ hCardIdentity_4 hy⟩

theorem coneEqSupIdentity (g : renamingGroup MixedAlphabetIndex) (y : W.M.F) : coneInProof_23 hd (g • y) = supIdentity g • coneInProof_23 hd y := by
  refine L2Filtration.ext (funext fun a => ?_)
  simp only [coneInProof_23, FiniteMassSubmoduleSystem.coneEqApp, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.stepEqAct]
  exact (appEqAct_2 W hd).choose_spec.2.2 g (y.step a)

theorem imageSupIdentity {I : Finset MixedAlphabetIndex} {y : W.M.F} (hy : RenamingDisjointCondition I y) :
    RenamingDisjointCondition (I.image (MixedAlphabetIndex.supIdentity 0)) (coneInProof_23 hd y) := by
  obtain ⟨σ, s, S₀, hs, hσ, hCardIdentity_4⟩ := sizeCarrierEqN I
  rw [coneIdentity_102 hd hs hσ hCardIdentity_4 hy]
  intro g I' hg hd'
  have hk : Renaming (s⁻¹ * g * s).1 (I'.image σ.symm) := renamingI hs hg
  have hdisj : Disjoint I (I'.image σ.symm) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    exact Finset.disjoint_left.1 hd' (Finset.mem_image_of_mem (MixedAlphabetIndex.supIdentity 0) hn)
      (by rw [← hσ _ hn, σ.apply_symm_apply]; exact hm)
  calc g • s • y = s • (s⁻¹ * g * s) • y := by
        rw [smul_smul, smul_smul]
        congr 1
        group
    _ = s • y := by rw [hy _ _ hk hdisj]

end ArtinLSeries.PlaceApproximation
