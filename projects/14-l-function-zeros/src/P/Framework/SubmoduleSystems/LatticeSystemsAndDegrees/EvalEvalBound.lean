module
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.FromRowsFromCols
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubCarrier
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
namespace InfAssocFromRowsTheory
open SubmoduleSystem SubmoduleSystem.Sub Matrix ClosedSubmoduleSystem

variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {T : ClosedSubmoduleSystem} {A : Type} {U : A → M.Sub Unit} {V : A → T.Sub Unit}
  {ι κ : Type} [Fintype ι] [Fintype κ]

section
variable (pure : ∀ a, T.IsPure (V a))
include pure

theorem submoduleSystemMembership {ρ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (a : κ → A) :
    (isUnitGtElim v fun i => V (a i)) ∈ T.C ρ ∧ (isUnitGtElim v fun i => V (a i)) ≤ T.o.pow ρ :=
  ⟨Finset.sup_induction (T.bot_mem' ρ) (fun _ h _ => (T.C ρ).sup_mem h) fun i _ =>
    T.map_mem_C _ _ (pure (a i)).1, supLeLe v fun i => (pure (a i)).2.1.trans_eq (ClosedSubmoduleSystem.nIdentity _)⟩

omit pure in
theorem evalEqAeval_4 (d : PosSubmoduleEquivTendstoLocallyData A ι) : d.eval V = ((isUnitGtElim d.v fun i => V (d.a i)) ⊓ comap d.k ⊥).map d.p := by
  simp only [PosSubmoduleEquivTendstoLocallyData.eval, tIdentity_6]

theorem evalBoundInProof_2 (d : PosSubmoduleEquivTendstoLocallyData A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  obtain ⟨hC, ho⟩ := submoduleSystemMembership pure d.v d.a
  exact evalEqAeval_4 d ▸ ⟨T.map_mem_C _ _ (T.inf_comap_mem_C _ _ hC _ (T.bot_mem' _)),
    monoIdentityLe _ (inf_le_left.trans ho)⟩

theorem inrBoundIdentity_13 (d : PosSubmoduleEquivTendstoLocallyData A ι) : T.localRank (T.inrBound (d.eval V)) =
    T.localRank (T.inrBound (isUnitGtElim (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.localRank (T.inrBound (isUnitGtElim (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hC, ho⟩ := submoduleSystemMembership pure d.v d.a
  have h₁ := inrBoundIdentity_2 (fromRows d.k d.p) hC ho
  have h₂ := inrBoundIdentity_2 d.k hC ho
  simp only [algebraMapMemSubmodule_3, subIdentity_33, ← inf_assoc] at h₁ h₂
  rw [evalEqAeval_4]
  linarith [inrBoundIdentity_2 d.p (T.inf_comap_mem_C d.k _ hC ⊥ (T.bot_mem' _)) (inf_le_left.trans ho)]

def evalEvalBound (d : PosSubmoduleEquivTendstoLocallyData A ι) : SubCarrier T ι := subCarrier_2 (d.eval V) (evalBoundInProof_2 pure d).1 (evalBoundInProof_2 pure d).2

theorem pureIdentity_2 (a : A) : (evalEvalBound pure (PosSubmoduleEquivTendstoLocallyData.gen a)).1 = V a :=
  (congrArg T.inrBound (PosSubmoduleEquivTendstoLocallyData.genIdentity_9 V a)).trans (inrBoundEqS (pure a))

theorem pureIdentity (d d' : PosSubmoduleEquivTendstoLocallyData A ι) : evalEvalBound pure (d.degreeOfLeN d') = evalEvalBound pure d ⊓ evalEvalBound pure d' :=
  Subtype.ext <| (congrArg T.inrBound (PosSubmoduleEquivTendstoLocallyData.evalIdentity_20 V d d')).trans <|
    inrBoundIdentity_4 (evalBoundInProof_2 pure d).1 (evalBoundInProof_2 pure d).2 (evalBoundInProof_2 pure d').1 (evalBoundInProof_2 pure d').2

theorem pureIdentity_3 (t : Matrix κ ι ℤ) (d : PosSubmoduleEquivTendstoLocallyData A ι) : evalEvalBound pure (d.map t) = subCarrier t (evalEvalBound pure d) := by
  refine Subtype.ext ((congrArg T.inrBound ((PosSubmoduleEquivTendstoLocallyData.evalIdentity_17 V t d).trans ?_)).trans
    (inrBoundIdentity_5 t (evalBoundInProof_2 pure d).1 (evalBoundInProof_2 pure d).2).symm)
  rw [tIdentity_6]
end

theorem subBound_4 (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    RealValuedLattice.rankDistance (S.map t : M.Sub κ) (S'.map t) ≤ RealValuedLattice.rankDistance S S' :=
  RealValuedLattice.subLeSubLeMapSupLe (fun _ _ => SubmoduleSystem.Sub.monoIdentity t)
    (fun X Y h => by
      show FiniteMassSubmoduleSystem.rank _ - FiniteMassSubmoduleSystem.rank _ ≤ FiniteMassSubmoduleSystem.rank _ - FiniteMassSubmoduleSystem.rank _
      linarith [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t X, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t Y, FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (inf_le_inf_right (comap t (⊥ : M.Sub κ)) h)]) S S'

private theorem matrixIdentity_923 {ρ μ : Type} [Fintype ρ] [Fintype μ] (v : Matrix ρ μ ℤ) (W : μ → M.Sub Unit) :
    columnSpan v W = isUnitGtElim (intMatrixCast ℚ v) W := by rw [FiniteMassSubmoduleSystem.submoduleSystemIdentity_7]; rfl

theorem subIdentity_26 (gen : ∀ (ι : Type) [Fintype ι], M.genClosure (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.IsPure (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.localRank (T.inrBound (isUnitGtElim v fun i => V (a i))) = FiniteMassSubmoduleSystem.rank (columnSpan v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → SubCarrier T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.localRank (f ι S).1 = FiniteMassSubmoduleSystem.rank S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (intMatrixCast ℚ t)) = subCarrier t (f ι S) := by
  have dense (ι : Type) [Fintype ι] (S : M.Sub ι) : S ∈ RealValuedLattice.isAlgClosedIsLocalRing {S | ∃ d : PosSubmoduleEquivTendstoLocallyData A ι, d.eval U = S} :=
    fun ε hε => ((gen ι).ge trivial ε hε).imp fun _ ⟨hB, isOpenMemTarget⟩ => ⟨PosSubmoduleEquivTendstoLocallyData.evalEqX top hB, isOpenMemTarget⟩
  have key (ι : Type) [Fintype ι] : ∃ f : M.Sub ι → SubCarrier T ι, (∀ d : PosSubmoduleEquivTendstoLocallyData A ι, f (d.eval U) = evalEvalBound pure d) ∧
      (∀ S, RealValuedLattice.val (f S) = RealValuedLattice.val S) ∧ ∀ S S', f (S ⊓ S') = f S ⊓ f S' := by
    obtain ⟨f, ext, val, inf⟩ := RealValuedLattice.appEqRel (L := M.Sub ι) (L' := SubCarrier T ι)
      (P := fun S X => ∃ d : PosSubmoduleEquivTendstoLocallyData A ι, d.eval U = S ∧ evalEvalBound pure d = X)
      (by
        rintro _ _ ⟨d, rfl, rfl⟩
        show T.localRank (T.inrBound _) = FiniteMassSubmoduleSystem.rank _
        rw [inrBoundIdentity_13 pure, PosSubmoduleEquivTendstoLocallyData.existsMatrixSub U d, rk, rk, matrixIdentity_923, matrixIdentity_923])
      (by
        rintro _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
        exact ⟨d.degreeOfLeN d', PosSubmoduleEquivTendstoLocallyData.evalIdentity_20 U d d', pureIdentity pure d d'⟩)
      (fun S ε hε => (dense ι S ε hε).elim fun B ⟨⟨d, hd⟩, isOpenMemTarget⟩ => ⟨B, ⟨_, d, hd, rfl⟩, isOpenMemTarget⟩)
    exact ⟨f, fun d => ext _ _ ⟨d, rfl, rfl⟩, val, inf⟩
  have iso (ι : Type) [Fintype ι] (S S' : M.Sub ι) :
      RealValuedLattice.rankDistance ((key ι).choose S) ((key ι).choose S') = RealValuedLattice.rankDistance S S' := by
    obtain ⟨-, val, inf⟩ := (key ι).choose_spec
    simp only [RealValuedLattice.addIdentity_27, ← inf, val]
  refine ⟨fun ι _ => (key ι).choose, fun a => ?_, fun ι _ => (key ι).choose_spec.2.1,
    fun ι _ => (key ι).choose_spec.2.2, fun ι κ _ _ t S => RealValuedLattice.leAntisymmLeOfForallPosLeAddEq (dense ι)
      (fun X Y => (iso κ _ _).trans_le (subBound_4 _ X Y)) (fun X Y => (subCarrierBound t _ _).trans_eq (iso ι X Y)) ?_ S⟩
  · dsimp only
    rw [← PosSubmoduleEquivTendstoLocallyData.genIdentity_9 U a, (key Unit).choose_spec.1, pureIdentity_2]
  · rintro _ ⟨d, rfl⟩
    rw [← PosSubmoduleEquivTendstoLocallyData.evalIdentity_17, (key κ).choose_spec.1, (key ι).choose_spec.1, pureIdentity_3]

end InfAssocFromRowsTheory
end ArithmeticProofFramework
