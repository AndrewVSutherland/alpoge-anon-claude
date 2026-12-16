module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.SubEqApp

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ZeroFreeHalfPlane.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

variable {Γ : Type} [Group Γ]


namespace IsoMapMapSupTheory

variable {B : PairCondition 𝔽 O M P 𝔓}

def liftInProof_27 (l : PairConditionAboveSubOrderIsoData B) : ToOrderEmbeddingOfMapLEIffTheory.Lift B.T O where
  M := l.N
  above := l.above
  range := l.range
  logLeNatAbs := l.logLeNatAbs
  map t X := by
    have h := l.map (toidealMvPowerSeries t) X
    have h2 : B.optionEquivLeftEqAeval_3 (toidealMvPowerSeries t) (l.above X) = (l.above X).map t := by
      unfold PairCondition.optionEquivLeftEqAeval_3; rw [B.iso_map, OrderIso.apply_symm_apply]
    rw [h2] at h; exact h
  comap t X := by
    have h := l.comap (toidealMvPowerSeries t) X
    have h2 : B.isRelPrimeBind (toidealMvPowerSeries t) (l.above X) = (l.above X).comap t := by
      unfold PairCondition.isRelPrimeBind; rw [B.matrixSub_5, OrderIso.apply_symm_apply]
    rw [h2] at h; exact h

theorem aboveEqGrpOver (l : PairConditionAboveSubOrderIsoData B) {κ : Type} [Fintype κ] (S : M.Sub κ) :
    ∃ X : l.N.Sub κ, l.above X = B.T.subInProof 1 (B.grpOver S) := by
  have hp := (B.hGrpOverIdentity S).1
  exact (l.range _).2 ⟨ToOrderEmbeddingOfMapLEIffTheory.hSMem hp.1, le_sup_right, ToOrderEmbeddingOfMapLEIffTheory.matrixGt_10 hp.2.1⟩

def singleInProof (l : PairConditionAboveSubOrderIsoData B) {κ : Type} [Fintype κ] (S : M.Sub κ) : l.N.Sub κ :=
  Classical.choose (aboveEqGrpOver l S)

theorem aboveEqGrpOver_2 (l : PairConditionAboveSubOrderIsoData B) {κ : Type} [Fintype κ] (S : M.Sub κ) :
    l.above (singleInProof l S) = B.T.subInProof 1 (B.grpOver S) :=
  Classical.choose_spec (aboveEqGrpOver l S)

theorem singleEqDetIdentity (l : PairConditionAboveSubOrderIsoData B) {κ : Type} [Fintype κ] {S : M.Sub κ} {X : l.N.Sub κ}
    (h : l.above X = B.T.subInProof 1 (B.grpOver S)) : singleInProof l S = X :=
  l.above.injective ((aboveEqGrpOver_2 l S).trans h.symm)

theorem monotoneSingle (l : PairConditionAboveSubOrderIsoData B) {κ : Type} [Fintype κ] : Monotone (singleInProof l (κ := κ)) := by
  intro S S' h
  rw [← l.above.le_iff_le, aboveEqGrpOver_2, aboveEqGrpOver_2]
  exact sup_le_sup_right (B.grpOver.monotone h) _

theorem unfoldClosedEq {κ : Type} [Fintype κ] (A : B.T.Sub κ) : B.T.localRank (B.T.subInProof 1 A) = B.T.localRank A := by
  unfold ClosedSubmoduleSystem.localRank ClosedSubmoduleSystem.subInProof
  rw [MeasuredSubmoduleSystem.relIdentity]

theorem relEqENNReal_55 {R' : Type} [CommRing R'] {N : FiniteMassSubmoduleSystem.{0} R'} {κ : Type} [Fintype κ] (X Y : N.Sub κ) :
    N.rel X Y = ENNReal.ofReal (FiniteMassSubmoduleSystem.rank (X ⊔ Y) - FiniteMassSubmoduleSystem.rank Y) := by
  rw [FiniteMassSubmoduleSystem.relEqENNReal_2, RealValuedLattice.relEqSub_2, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq]

theorem relIdentity_105 (l : PairConditionAboveSubOrderIsoData B) {κ : Type} [Fintype κ] (X Y : l.N.Sub κ) :
    l.N.rel X Y = B.T.rel (l.above X) (l.above Y) := by
  have hs : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := (liftInProof_27 l).aboveIdentity X Y
  have hY : ToOrderEmbeddingOfMapLEIffTheory.low B.T κ ≤ l.above Y := (liftInProof_27 l).lowBound Y
  have hPrimrecSuccEqZero_7 : l.above X ≤ B.T.o.pow κ := (liftInProof_27 l).aboveBound X
  have hAboveEqAboveBound : l.above Y ≤ B.T.o.pow κ := (liftInProof_27 l).aboveBound Y
  have hXY : l.above Y ≤ l.above X ⊔ l.above Y := le_sup_right
  have haddImpl := B.T.rel_add hY hXY
  have hne1 : B.T.rel (l.above X ⊔ l.above Y) (l.above Y) ≠ ⊤ :=
    ne_top_of_le_ne_top (ToOrderEmbeddingOfMapLEIffTheory.relDistinct_7 (sup_le hPrimrecSuccEqZero_7 hAboveEqAboveBound))
      (MeasuredSubmoduleSystem.relBound _ _ hY)
  have hne2 : B.T.rel (l.above Y) (ToOrderEmbeddingOfMapLEIffTheory.low B.T κ) ≠ ⊤ :=
    ToOrderEmbeddingOfMapLEIffTheory.relDistinct_7 hAboveEqAboveBound
  rw [relEqENNReal_55, l.logLeNatAbs, l.logLeNatAbs, hs]
  unfold ClosedSubmoduleSystem.localRank
  change ENNReal.ofReal ((B.T.rel (l.above X ⊔ l.above Y) (ToOrderEmbeddingOfMapLEIffTheory.low B.T κ)).toReal -
    (B.T.rel (l.above Y) (ToOrderEmbeddingOfMapLEIffTheory.low B.T κ)).toReal) = _
  rw [haddImpl, ENNReal.toReal_add hne1 hne2, add_sub_cancel_right, ENNReal.ofReal_toReal hne1, MeasuredSubmoduleSystem.relIdentity]

theorem relIdentity_111 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] {N₁ : FiniteMassSubmoduleSystem.{0} R₁} {N₂ : FiniteMassSubmoduleSystem.{0} R₂}
    {κ : Type} [Fintype κ] (f : N₁.Sub κ → N₂.Sub κ) (hs : ∀ X Y, f (X ⊔ Y) = f X ⊔ f Y)
    (hl : ∀ X, FiniteMassSubmoduleSystem.rank (f X) = FiniteMassSubmoduleSystem.rank X) (X Y : N₁.Sub κ) : N₂.rel (f X) (f Y) = N₁.rel X Y := by
  rw [relEqENNReal_55, relEqENNReal_55, ← hs, hl, hl]

theorem isAlgebraicToAlgebra (hP : ((P : ℕ) : O) ∈ 𝔓) [𝔓.IsMaximal] (ι' : O ⧸ 𝔓 →+* AlgebraicClosureZMod P) :
    @Algebra.IsAlgebraic (O ⧸ 𝔓) (AlgebraicClosureZMod P) _ _ ι'.toAlgebra := by
  letI : Field (O ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  letI : Algebra (O ⧸ 𝔓) (AlgebraicClosureZMod P) := ι'.toAlgebra
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : CharP (O ⧸ 𝔓) P := (CharP.charP_iff_prime_eq_zero P.2).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]; exact hP)
  letI := ZMod.algebra (O ⧸ 𝔓) P
  haveI : IsScalarTower (ZMod P) (O ⧸ 𝔓) (AlgebraicClosureZMod P) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact Algebra.IsAlgebraic.tower_top (K := ZMod P) (L := O ⧸ 𝔓) (A := AlgebraicClosureZMod P)

theorem appIdentity_64 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ R₂] {N₁ : FiniteMassSubmoduleSystem.{0} R₁}
    {N₂ : FiniteMassSubmoduleSystem.{0} R₂} (e : FiniteMassSubmoduleSystem.AppSubMatrixDistribSMulData N₁ N₂) {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : N₁.Sub κ)
    (Y : N₁.Sub κ') : e.app _ (X.directSum Y) = (e.app κ X).directSum (e.app κ' Y) := by
  rw [SubmoduleSystem.Sub.directSumSubmodulesEqComap, SubmoduleSystem.Sub.directSumSubmodulesEqComap, OrderIso.map_inf, e.hAppIdentity, e.hAppIdentity]
  congr 2 <;> ext i j <;> simp [selImpl]

end IsoMapMapSupTheory

theorem bNeMvPolynomial (B : PairCondition 𝔽 O M P 𝔓) (ι : O →+* AlgebraicClosureZMod P) (hkerImpl : RingHom.ker ι = 𝔓) [𝔓.IsMaximal]
    (a : B.T.Action Γ) (elimInProof_8 : FiniteMassSubmoduleSystem.ClosedAppSubAppData Γ M)
    (hEqInProof_34 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ), a.app g (B.grpOver S) = B.grpOver ((elimInProof_8.hom g).app κ S))
    (hopImpl : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      ∀ S ∈ B.T.C κ, a.app g (B.optionEquivLeftEqAeval_3 t S) = B.optionEquivLeftEqAeval_3 t (a.app g S)) :
    ∃ (R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)) (Z : DepSubalgebraEndDegreeDepData B ι R) (constantSizeCInProof : FiniteMassSubmoduleSystem.ClosedAppSubAppData Γ R),
      ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ), Z.red ((elimInProof_8.hom g).app κ S) = (constantSizeCInProof.hom g).app κ (Z.red S) := by
  classical
  obtain ⟨l⟩ := aboveRange B
  obtain ⟨N', ⟨e⟩⟩ := existsKillSubmoduleSystem (𝔓 := 𝔓) l.N l.aevalElim
  letI : Field (O ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  have hmem : ∀ a ∈ 𝔓, ι a = 0 := fun a ha => by rw [← RingHom.mem_ker, hkerImpl]; exact ha
  let ι' : O ⧸ 𝔓 →+* AlgebraicClosureZMod P := Ideal.Quotient.lift 𝔓 ι hmem
  letI : Algebra (O ⧸ 𝔓) (AlgebraicClosureZMod P) := ι'.toAlgebra
  have hP : ((P : ℕ) : O) ∈ 𝔓 := hkerImpl ▸ ZeroFreeHalfPlane.Field.ringHomMembership ι
  haveI : Algebra.IsAlgebraic (O ⧸ 𝔓) (AlgebraicClosureZMod P) := IsoMapMapSupTheory.isAlgebraicToAlgebra hP ι'
  obtain ⟨R, ⟨toAffinePoint⟩⟩ := FiniteMassSubmoduleSystem.existsBaseChange (K := O ⧸ 𝔓) (K' := AlgebraicClosureZMod P) N'
  obtain ⟨matrixInProof_63, haN⟩ := l.subEqApp a hopImpl
  obtain ⟨subInProof_190, hMatrixEqLam⟩ := subEqApp_2 e matrixInProof_63
  obtain ⟨constantSizeCInProof, haR⟩ := toAffinePoint.subEqApp subInProof_190
  have hcomp : ∀ {κ κ' : Type} (t : Matrix κ' κ O),
      (t.map (algebraMap O (O ⧸ 𝔓))).map (algebraMap (O ⧸ 𝔓) (AlgebraicClosureZMod P)) = t.map ι := by
    intro κ κ' t
    rw [Matrix.map_map]
    congr 1
  have hMatrixSub_5 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A C : B.T.Sub κ),
      B.optionEquivLeftEqAeval_3 t (A ⊔ C) = B.optionEquivLeftEqAeval_3 t A ⊔ B.optionEquivLeftEqAeval_3 t C := by
    intro κ κ' _ _ t A C
    unfold PairCondition.optionEquivLeftEqAeval_3
    rw [OrderIso.map_sup, SubmoduleSystem.Sub.subDirectSumSubmodules, OrderIso.map_sup]
  have hMatrix_18 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      B.optionEquivLeftEqAeval_3 t (ToOrderEmbeddingOfMapLEIffTheory.low B.T κ) ≤ ToOrderEmbeddingOfMapLEIffTheory.low B.T κ' := by
    intro κ κ' _ _ t
    have h := l.map t ⊥
    have hb : ∀ {μ : Type} [Fintype μ], l.above (⊥ : l.N.Sub μ) = ToOrderEmbeddingOfMapLEIffTheory.low B.T μ :=
      fun {μ} _ => (IsoMapMapSupTheory.liftInProof_27 l).aboveEqLow
    rw [SubmoduleSystem.Sub.subEqBot_2, hb, hb] at h
    exact h ▸ le_sup_left
  have hMatrixSub_4 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
      l.above ((IsoMapMapSupTheory.singleInProof l S).map t) = B.optionEquivLeftEqAeval_3 t (B.grpOver S) ⊔ ToOrderEmbeddingOfMapLEIffTheory.low B.T κ' := by
    intro κ κ' _ _ t S
    rw [l.map, IsoMapMapSupTheory.aboveEqGrpOver_2]
    change B.optionEquivLeftEqAeval_3 t (B.grpOver S ⊔ ToOrderEmbeddingOfMapLEIffTheory.low B.T κ) ⊔ _ = _
    rw [hMatrixSub_5, sup_assoc, sup_eq_right.2 (hMatrix_18 t)]
  have hValueNonneg_53 : ∀ {κ : Type} [Fintype κ] (X : l.N.Sub κ), FiniteMassSubmoduleSystem.rank (toAffinePoint.app κ (e.app κ X)) = FiniteMassSubmoduleSystem.rank X :=
    fun X => by rw [toAffinePoint.hSubGt, e.hSubGt]
  have hR : R.mass = 1 := by
    have h1 : toAffinePoint.app Unit (e.app Unit (⊤ : l.N.Sub Unit)) = ⊤ := by
      rw [OrderIso.map_top]; exact (toAffinePoint.app Unit).map_top'
    have h2 := hValueNonneg_53 (⊤ : l.N.Sub Unit)
    rw [h1] at h2
    unfold FiniteMassSubmoduleSystem.mass
    rw [h2]
    exact l.eNNRealLeMetric
  let red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.toSubmoduleSystem.Sub κ := fun {κ} _ =>
    ⟨fun S => toAffinePoint.app κ (e.app κ (IsoMapMapSupTheory.singleInProof l S)),
      fun S S' h => OrderHomClass.mono (toAffinePoint.app κ) ((e.app κ).monotone (IsoMapMapSupTheory.monotoneSingle l h))⟩
  have hred : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), red S = toAffinePoint.app κ (e.app κ (IsoMapMapSupTheory.singleInProof l S)) :=
    fun _ => rfl
  have hMatrixSub_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
      (red S).map (t.map ι) = toAffinePoint.app κ' (e.app κ' ((IsoMapMapSupTheory.singleInProof l S).map t)) := by
    intro κ κ' _ _ t S
    rw [e.kroneckerMapApplyOneApplyEq, toAffinePoint.kroneckerMapApplyOneApplyEq, hcomp, hred]
  have hRedIdentity_9 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), FiniteMassSubmoduleSystem.rank (M := R) (red S) = FiniteMassSubmoduleSystem.rank S := by
    intro κ _ S
    rw [hred, hValueNonneg_53, l.logLeNatAbs, IsoMapMapSupTheory.aboveEqGrpOver_2, IsoMapMapSupTheory.unfoldClosedEq, (B.hGrpOverIdentity S).2]
  refine ⟨R,
    { ker := hkerImpl
      hOneIdentity_5 := hR
      red := red
      finrankBoundPolynomialIdentity := hRedIdentity_9
      redEqTop := ?_
      polynomialIdentityIdentity_3 := ?_
      polynomialIdentityBound := ?_
      matrixSub_3 := ?_
      matrixSub_9 := ?_ }, constantSizeCInProof, ?_⟩
  · by_contra h
    have hlt := FiniteMassSubmoduleSystem.strictMono_rank (M := R) (lt_of_le_of_ne le_top h)
    rw [hRedIdentity_9] at hlt
    have h1 : FiniteMassSubmoduleSystem.rank (⊤ : M.Sub Unit) = 1 := B.matrixIdentity_7
    have h2 : FiniteMassSubmoduleSystem.rank (⊤ : R.Sub Unit) = 1 := hR
    linarith
  · intro κ κ' _ _ S S'
    rw [hred, hred, hred, ← toAffinePoint.appIdentity_9, ← IsoMapMapSupTheory.appIdentity_64]
    congr 2
    apply IsoMapMapSupTheory.singleEqDetIdentity
    have ho : l.above (SubmoduleSystem.Sub.directSum (IsoMapMapSupTheory.singleInProof l S) (IsoMapMapSupTheory.singleInProof l S')) =
        (l.above (IsoMapMapSupTheory.singleInProof l S)).directSum (l.above (IsoMapMapSupTheory.singleInProof l S')) :=
      (IsoMapMapSupTheory.liftInProof_27 l).aboveIdentity_3 _ _
    have hw : B.T.subInProof 1 ((B.grpOver S).directSum (B.grpOver S')) =
        (B.T.subInProof 1 (B.grpOver S)).directSum (B.T.subInProof 1 (B.grpOver S')) := by
      show _ ⊔ ToOrderEmbeddingOfMapLEIffTheory.low B.T (κ ⊕ κ') = (_ ⊔ ToOrderEmbeddingOfMapLEIffTheory.low B.T κ).directSum (_ ⊔ ToOrderEmbeddingOfMapLEIffTheory.low B.T κ')
      rw [ToOrderEmbeddingOfMapLEIffTheory.lowIdentity_3, SubmoduleSystem.Sub.directSumSubmodulesIdentity_5]
    rw [ho, IsoMapMapSupTheory.aboveEqGrpOver_2, IsoMapMapSupTheory.aboveEqGrpOver_2,
      ← hw, B.subInProof_17]
  · intro κ κ' _ _ t S
    rw [hMatrixSub_2, hred]
    refine OrderHomClass.mono (toAffinePoint.app κ') ((e.app κ').monotone ?_)
    rw [← l.above.le_iff_le, hMatrixSub_4, IsoMapMapSupTheory.aboveEqGrpOver_2]
    exact sup_le_sup_right (B.toLinearMapIdentity t S) _
  · intro κ κ' _ _ t S
    rw [hMatrixSub_2, hred]
    rw [IsoMapMapSupTheory.relIdentity_111 (fun X => toAffinePoint.app κ' (e.app κ' X))
      (fun X Y => by rw [OrderIso.map_sup]; exact (toAffinePoint.app κ').map_sup' _ _) hValueNonneg_53, IsoMapMapSupTheory.relIdentity_105, hMatrixSub_4, IsoMapMapSupTheory.aboveEqGrpOver_2]
    exact MeasuredSubmoduleSystem.relLeENNReal _ _ _ _
  · intro κ κ' _ _ t S
    rw [hMatrixSub_2, hValueNonneg_53, l.logLeNatAbs, hMatrixSub_4]
    exact IsoMapMapSupTheory.unfoldClosedEq _
  · intro g κ _ S
    change toAffinePoint.app κ (e.app κ (IsoMapMapSupTheory.singleInProof l ((elimInProof_8.hom g).app κ S))) =
      (constantSizeCInProof.hom g).app κ (toAffinePoint.app κ (e.app κ (IsoMapMapSupTheory.singleInProof l S)))
    have hx : IsoMapMapSupTheory.singleInProof l ((elimInProof_8.hom g).app κ S) = (matrixInProof_63.hom g).app κ (IsoMapMapSupTheory.singleInProof l S) := by
      apply IsoMapMapSupTheory.singleEqDetIdentity
      rw [haN, IsoMapMapSupTheory.aboveEqGrpOver_2]
      change a.app g (B.grpOver S ⊔ ToOrderEmbeddingOfMapLEIffTheory.low B.T κ) = B.grpOver _ ⊔ ToOrderEmbeddingOfMapLEIffTheory.low B.T κ
      rw [a.sup g _ (B.hGrpOverIdentity S).1.1 _ ToOrderEmbeddingOfMapLEIffTheory.lowMembership, hEqInProof_34, a.appIdentity_8]
    rw [hx, hMatrixEqLam, haR]

end ArtinLSeries.PlaceApproximation
