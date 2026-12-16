module
public import P.ResidueGeometry.FiltrationSystems.WittVectorIdentity
public import P.ResidueGeometry.AdaptedBases.FgSpanSingletonIsCompl
import P.ResidueGeometry.FiltrationSystems.MeasurePrimeLeMatrix
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FlatPar

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

structure SubringLamCondition (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  pf : IsWindowRangeWeight p γ
  le : ∀ μ, γ μ ≤ lam
  pos : 0 < weightInner p γ γ

namespace PrimePowerFiltrationSystem
variable (S : PrimePowerFiltrationSystem D) (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)

def spanRange_6 (m d : ℕ) : W.M.F :=
  boxSum (Finset.range d) (fun l => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) ⊞₂
    lam • negCoordinateFiltration W (coordIndices (p ^ (m + 1)) ι d)

open Classical in
def wittVectorLow (N : subringInProof_5 p m) : W.M.F :=
  if N.FG then S.wittVector_4 γ ι N else
    if h : ∃ d, ∀ l, d ≤ l → basisVec l ∈ N then
      S.wittVector_4 γ ι (N ⊓ low p m h.choose) ⊞₂ S.spanRange_6 γ lam ι m h.choose else 0

variable {γ lam ι} {N C : subringInProof_5 p m} {d : ℕ}

theorem lamEqWittVector (h : N.FG) : S.wittVectorLow γ lam ι N = S.wittVector_4 γ ι N := by
  simp [wittVectorLow, h]

variable [W.IsDense] (ok : SubringLamCondition p γ lam)
include ok

open SupportSingleSubsetIsDenseTheory IioEqRangeMapValEmbeddingUnivTheory

private theorem lamLeMatrix_2 (m d : ℕ) : L2Filtration.IsOpposite (S.wittVector_4 γ ι (low p m d)) (S.spanRange_6 γ lam ι m d) ∧
    IsPolarToInvariants (S.spanRange_6 γ lam ι m d) ∧ RenamingDisjointCondition (coordIndices (p ^ (m + 1)) ι d) (S.spanRange_6 γ lam ι m d) ∧
    ∀ u, RenamingDisjointCondition (coordIndices (p ^ (m + 1)) ι d) u → lam * conePairing u (entropyFiltration W (submoduleSize (coordIndices (p ^ (m + 1)) ι d))) ≤
      conePairing u (S.wittVector_4 γ ι (low p m d)) +
        conePairing u (boxSum (Finset.range d) fun l => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) →
      L2Filtration.PairingsCancelOnSteps (S.wittVector_4 γ ι (low p m d)) (S.spanRange_6 γ lam ι m d) u := by
  obtain ⟨hN, hF⟩ := matrixConditionSpan_2 (fun l => coneLam S ok.pf (submoduleZModSubmoduleSubfield (ι := ι) (m := m) l) lam) d
  have c := pointSubmoduleMatrixCondition (B := FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (m + 1)) ι d))
    ⟨hN, subringIff_3.2 (hF.renamingZIdentity (dependsOnSubmoduleSize _))⟩ (subringIff_3.2 (rangeImageWittVector S ok.pf le_rfl))
    (wittVectorEqLam S ok.pf ok.le d)
  simp only [subringIff_3, oneSmulSubringEq] at c
  exact c

theorem wittVectorLow_2 (m d : ℕ) : L2Filtration.IsOpposite (S.wittVector_4 γ ι (low p m d)) (S.spanRange_6 γ lam ι m d) ∧
    IsPolarToInvariants (S.spanRange_6 γ lam ι m d) ∧ RenamingDisjointCondition (coordIndices (p ^ (m + 1)) ι d) (S.spanRange_6 γ lam ι m d) :=
  let ⟨o, n, l, _⟩ := S.lamLeMatrix_2 ok m d
  ⟨o, n, l⟩

theorem wittVectorLow_3 (h : N ≤ low p m d) :
    L2Filtration.PairingsCancelOnSteps (S.wittVector_4 γ ι (low p m d)) (S.spanRange_6 γ lam ι m d) (S.wittVector_4 γ ι N) := by
  refine (S.lamLeMatrix_2 ok m d).2.2.2 _ (rangeImageWittVector S ok.pf h) ?_
  have e := measurePrimeEqLam ok.pf ok.le
  have hc := measurePrimeLeMatrix S ok.pf (lam := lam) (ι := ι) h
  rw [matrixIdentity, matrixEqBot_3 S ok.pf h, matrixEqMeasurePrime_2 S ok.pf (leLowIff (lowInProof d) h) (lowInProof d),
    inf_eq_left.2 h]
  linarith [congrArg (· * logbToAddSubgroup N ⊥) e]

private theorem wittVectorIdentity_58 (h : basisVec d ∈ C) :
    S.wittVector_4 γ ι (C ⊓ low p m (d + 1)) ⊞₂ S.spanRange_6 γ lam ι m (d + 1) =
      S.wittVector_4 γ ι (C ⊓ low p m d) ⊞₂ S.spanRange_6 γ lam ι m d := by
  have hγ := ok.pf
  have e := rangeImageIdentity (ι := ι) (p ^ (m + 1)) d
  have sub : coordIndices (p ^ (m + 1)) ι d ⊆ coordIndices (p ^ (m + 1)) ι (d + 1) := e ▸ Finset.subset_union_left
  have hSubmoduleMatrixIdentity_8 : RenamingDisjointCondition (coordIndices (p ^ (m + 1)) ι (d + 1)) (entropyFiltration W (submoduleSize (imageInjective (p ^ (m + 1)) ι {d}))) :=
    (subringIff_3.1 (FamElimInrDepNilData.subringTop (FamElimInrDepNilData.cardLeMul _)).1).mono (e ▸ Finset.subset_union_right)
  have hInfLeRightIdentity := rangeImageWittVector S hγ (ι := ι) (inf_le_right : C ⊓ low p m d ≤ _)
  have cbImpl := matrixConditionSpan_2 (fun l => coneLam S hγ (submoduleZModSubmoduleSubfield (ι := ι) (m := m) l) lam)
  have hLtSuccSelfIdentity := (cbImpl d).2.renamingZIdentity (dependsOnSubmoduleSize _)
  unfold spanRange_6
  rw [elimStepConditionEq (rangeImageWittVector S hγ inf_le_right) ((cbImpl (d + 1)).2.renamingZIdentity
      (dependsOnSubmoduleSize _)), elimStepConditionEq hInfLeRightIdentity hLtSuccSelfIdentity, unionIdentity (disjointRangeImage _ d), ← rangeImageIdentity,
    boxIdentity, elimStepConditionEq (((isClosedInProof _).1.box _ (hInfLeRightIdentity.mono sub) _ (hLtSuccSelfIdentity.mono sub)))
      ((isClosedInProof _).1.smul _ _ hSubmoduleMatrixIdentity_8)]
  congr 1
  have du := lamInProof_25 S hγ ok.le (submoduleZModSubmoduleSubfield (ι := ι) (m := m) d)
  obtain ⟨𝒦, hK, mem⟩ := flatMem (s := Finset.range (d + 1))
    (Z := fun l => isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) (submoduleSubfieldGt _) fun l _ => coneLam S hγ (submoduleZModSubmoduleSubfield l) lam
  rw [lowEqSpan h, wittVectorEqSubmoduleSubfield S hγ inf_le_right, Finset.range_add_one,
    spanIdentity_4 hK Finset.notMem_range_self (Finset.range_add_one ▸ mem),
    (distIdentity_2 (indepSubmoduleSubfield d) du.topInProof_2 du.matrixCondition_13 du.box du.fix du.fix' (submoduleMatrixSubmoduleSize S hγ inf_le_right)
      (cbImpl d).2).2.2,
    S.lamIdentity_10 hγ ok.le (submoduleZModSubmoduleSubfield d), submoduleSubfieldEqSubmoduleSize, boxMidIdentityEq]

private theorem wittVectorIdentity_122 (h : ∀ l, d ≤ l → basisVec l ∈ C) {d' : ℕ} (hd : d ≤ d') :
    S.wittVector_4 γ ι (C ⊓ low p m d') ⊞₂ S.spanRange_6 γ lam ι m d' =
      S.wittVector_4 γ ι (C ⊓ low p m d) ⊞₂ S.spanRange_6 γ lam ι m d := by
  induction d', hd using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (S.wittVectorIdentity_58 ok (h k hk)).trans ih

theorem lamEqWittVector_2 (h : ∀ l, d ≤ l → basisVec l ∈ C) :
    S.wittVectorLow γ lam ι C = S.wittVector_4 γ ι (C ⊓ low p m d) ⊞₂ S.spanRange_6 γ lam ι m d := by
  have hex : ∃ d, ∀ l, d ≤ l → basisVec l ∈ C := ⟨d, h⟩
  unfold wittVectorLow
  split_ifs with h₁
  · exact absurd h₁ (AtTopCondition_4.notLowIffMem (eventually_atTop.2 hex))
  rw [← S.wittVectorIdentity_122 ok hex.choose_spec (le_max_left _ d), S.wittVectorIdentity_122 ok h (le_max_right _ d)]

theorem lamRangeImage (h : ModulesCondition N) :
    IsPolarToInvariants (S.wittVectorLow γ lam ι N) ∧ ∃ d, RenamingDisjointCondition (coordIndices (p ^ (m + 1)) ι d) (S.wittVectorLow γ lam ι N) := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := lowIff.1 h
    rw [S.lamEqWittVector h]
    exact ⟨(S.matrixConditionEqBot ok.pf h).1, d, rangeImageWittVector S ok.pf hd⟩
  obtain ⟨d, hd⟩ := eventually_atTop.1 h
  obtain ⟨topInProof, topInProof_2, on⟩ := S.wittVectorLow_2 ok (ι := ι) m d
  have s := matrixCondition_5 topInProof ⟨(S.matrixConditionEqBot ok.pf (lowInProof d)).1, _, rangeImageWittVector S ok.pf le_rfl⟩
    ⟨topInProof_2, _, on⟩ (S.matrixConditionEqBot ok.pf (leLowIff (lowInProof d) inf_le_right)).1
    (S.wittVectorLow_3 ok (N := N ⊓ low p m d) inf_le_right) 1
  simp only [one_smul] at s
  rw [S.lamEqWittVector_2 ok hd]
  exact ⟨s.2, d, (isClosedInProof _).1.box _ (rangeImageWittVector S ok.pf inf_le_right) _ on⟩

private theorem spanRangeEqZero (m d : ℕ) : S.spanRange_6 γ lam ι m d ⊞₂ S.wittVector_4 γ ι (low p m d) = 0 :=
  (boxMidIdentityEq _ _).trans (S.wittVectorLow_2 ok m d).1

private theorem spanRangeLam_2 (h : N ≤ low p m d) :
    RadialMetricAction.IdealIndRenameBindData (S.spanRange_6 γ lam ι m d) (S.wittVector_4 γ ι (low p m d)) (S.wittVector_4 γ ι N) :=
  IdealIndRenameBindData.symm (((S.wittVectorLow_2 ok m d).1.sEqStep _).1 (S.wittVectorLow_3 ok h))

private theorem matrixEqBot_7 (h : N ≤ low p m d) :
    conePairing (S.wittVector_4 γ ι N) (S.spanRange_6 γ lam ι m d) = -(weightInner p γ γ * logbToAddSubgroup N ⊥) := by
  have := S.spanRangeLam_2 ok (ι := ι) h
  rw [RadialMetricAction.IdealIndRenameBindData, matrixEqBot_2 S ok.pf ok.pf h] at this
  linarith

omit ok [W.IsDense] in
private theorem cMembership_6 (hN : N.FG) (hC : AtTopCondition_4 C) :
    ∃ d, N ≤ low p m d ∧ ∀ l, d ≤ l → basisVec l ∈ C := by
  obtain ⟨d, hd⟩ := lowIff.1 hN
  obtain ⟨d', hd'⟩ := eventually_atTop.1 hC
  exact ⟨max d d', hd.trans (lowBound_3 (le_max_left _ _)),
    fun l hl => hd' l ((le_max_right _ _).trans hl)⟩

omit ok [Fact p.Prime] [W.IsDense] in
private theorem existsEventuallyAtTopAnd {C' : subringInProof_5 p m} (hC : AtTopCondition_4 C) (hC' : AtTopCondition_4 C') :
    ∃ d, (∀ l, d ≤ l → basisVec l ∈ C) ∧ ∀ l, d ≤ l → basisVec l ∈ C' := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 (hC.and hC')
  exact ⟨d, fun l hl => (hd l hl).1, fun l hl => (hd l hl).2⟩

private theorem lamIdentity_40 (hN : N.FG) (hC : AtTopCondition_4 C) :
    S.wittVectorLow γ lam ι N ⊞₂ S.wittVectorLow γ lam ι C = S.wittVectorLow γ lam ι (N ⊔ C) ⊞₂ S.wittVectorLow γ lam ι (N ⊓ C) := by
  obtain ⟨d, hNdImpl, carrierInProof_16⟩ := cMembership_6 hN hC
  have o := S.spanRangeEqZero ok (ι := ι) m d
  have par := fun {B : subringInProof_5 p m} (hB : B ≤ low p m d) => S.spanRangeLam_2 ok (ι := ι) hB
  have hA : C ⊓ low p m d ≤ low p m d := inf_le_right
  have e : N ⊓ (C ⊓ low p m d) = N ⊓ C := by
    rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans hNdImpl)]
  rw [S.lamEqWittVector hN, S.lamEqWittVector_2 ok carrierInProof_16, S.lamEqWittVector_2 ok fun l hl => le_sup_right (a := N) (carrierInProof_16 l hl),
    S.lamEqWittVector (leLowIff hN inf_le_left), sup_inf_assoc_of_le _ hNdImpl, ← IdealIndRenameBindData.elimInProof o (par hNdImpl) (par hA),
    wittVectorIdentity_15 S ok.pf hN (leLowIff (lowInProof d) hA), e]
  conv_rhs => rw [boxMidIdentityEq, ← IdealIndRenameBindData.elimInProof o (par (inf_le_left.trans hNdImpl)) (par (sup_le hNdImpl hA))]
  rw [boxMidIdentityEq (S.wittVector_4 γ ι (N ⊓ C))]

private theorem lamIdentity_57 {C' : subringInProof_5 p m} (hC : AtTopCondition_4 C) (hC' : AtTopCondition_4 C') :
    S.wittVectorLow γ lam ι C ⊞₂ S.wittVectorLow γ lam ι C' = S.wittVectorLow γ lam ι (C ⊔ C') ⊞₂ S.wittVectorLow γ lam ι (C ⊓ C') := by
  obtain ⟨d, h, h'⟩ := existsEventuallyAtTopAnd hC hC'
  have o := S.spanRangeEqZero ok (ι := ι) m d
  have par := fun {B : subringInProof_5 p m} (hB : B ≤ low p m d) => S.spanRangeLam_2 ok (ι := ι) hB
  have topIdentity := fun {A A' : subringInProof_5 p m} (hA : A ≤ low p m d) (hA' : A' ≤ low p m d) =>
    UnionSdiffOfSubsetDisjointSdiffTheory.elimHxEq o o (par hA) (par hA') (par hA) (par hA') (matrixIdentitySmul o)
  rw [S.lamEqWittVector_2 ok h, S.lamEqWittVector_2 ok h', S.lamEqWittVector_2 ok fun l hl => le_sup_left (b := C') (h l hl),
    S.lamEqWittVector_2 ok fun l hl => Submodule.mem_inf.2 ⟨h l hl, h' l hl⟩, lowIdentity_10 h h',
    inf_inf_distrib_right,
    ← topIdentity inf_le_right inf_le_right,
    wittVectorIdentity_15 S ok.pf (leLowIff (lowInProof d) inf_le_right) (leLowIff (lowInProof d) inf_le_right),
    topIdentity (sup_le inf_le_right inf_le_right) (inf_le_left.trans inf_le_right)]

private theorem matrixEqMul_10 (hN : N.FG) (hC : AtTopCondition_4 C) :
    conePairing (S.wittVectorLow γ lam ι N) (S.wittVectorLow γ lam ι C) = -(weightInner p γ γ * logbToAddSubgroup N C) := by
  obtain ⟨d, hNdImpl, carrierInProof_16⟩ := cMembership_6 hN hC
  have hA : C ⊓ low p m d ≤ low p m d := inf_le_right
  rw [S.lamEqWittVector hN, S.lamEqWittVector_2 ok carrierInProof_16, IdealIndRenameBindData.matrixBound (S.spanRangeEqZero ok m d) (S.spanRangeLam_2 ok hA)
      (S.spanRangeLam_2 ok hNdImpl), matrixEqMeasurePrime_2 S ok.pf hN (leLowIff (lowInProof d) hA), S.matrixEqBot_7 ok hNdImpl,
    botIdentity_24 hN C, ← inf_assoc,
    inf_eq_left.2 (inf_le_left.trans hNdImpl)]
  ring

omit ok [W.IsDense] in
private theorem matrixIdentity_934 {n n' x y : W.M.F} (o : n ⊞₂ n' = 0) (hx : IdealIndRenameBindData n n' x) (hy : IdealIndRenameBindData n n' y) :
    conePairing (x ⊞₂ n) (y ⊞₂ n) = conePairing x y + conePairing x n + conePairing y n + conePairing n n := by
  rw [IdealIndRenameBindData.matrixBound o hy (hx.box o (matrixIdentitySmul o)), matrixIdentity (x ⊞₂ n) y, IdealIndRenameBindData.matrixBound o hx hy,
    matrixIdentity (x ⊞₂ n) n, IdealIndRenameBindData.matrixBound o hx (matrixIdentitySmul o), matrixIdentity n x, matrixIdentity y x]
  ring

private theorem matrixEqTop {C' : subringInProof_5 p m} (hC : AtTopCondition_4 C) (hC' : AtTopCondition_4 C') :
    conePairing (S.wittVectorLow γ lam ι C) (S.wittVectorLow γ lam ι C') = weightInner p γ γ * logbToAddSubgroup ⊤ (C ⊔ C') := by
  obtain ⟨d, h, h'⟩ := existsEventuallyAtTopAnd hC hC'
  have o := S.spanRangeEqZero ok (ι := ι) m d
  have par := fun {B : subringInProof_5 p m} (hB : B ≤ low p m d) => S.spanRangeLam_2 ok (ι := ι) hB
  have hA : C ⊓ low p m d ≤ low p m d := inf_le_right
  have hA' : C' ⊓ low p m d ≤ low p m d := inf_le_right
  have fg := fun {B : subringInProof_5 p m} (hB : B ≤ low p m d) => leLowIff (lowInProof d) hB
  have mod := congrArg (weightInner p γ γ * ·) (botIdentity_10 (fg hA) (fg hA'))
  rw [S.lamEqWittVector_2 ok h, S.lamEqWittVector_2 ok h', matrixIdentity_934 o (par hA) (par hA'), matrixEqMeasurePrime_2 S ok.pf (fg hA) (fg hA'),
    S.matrixEqBot_7 ok hA, S.matrixEqBot_7 ok hA', matrixEqPow, ← (matrixIdentity_21 o).1, (S.matrixConditionEqBot ok.pf (lowInProof d)).2.2,
    topEqLow fun l hl => le_sup_left (b := C') (h l hl), lowIdentity_10 h h']
  linarith

theorem lamInProof_23 : SubfieldSubringMassModulesData m (weightInner p γ γ) (S.wittVectorLow γ lam ι) where
  mass := W.mass
  pos := ok.pos
  bot := (S.lamEqWittVector Submodule.fg_bot).trans (S.wittVectorEqZero ok.pf)
  top := by
    rw [S.lamEqWittVector_2 ok (d := 0) fun _ _ => Submodule.mem_top, top_inf_eq, boxMidIdentityEq]
    exact S.spanRangeEqZero ok m 0
  mod N N' hN hN' := by
    rcases hN with hN | hN <;> rcases hN' with hN' | hN'
    · rw [S.lamEqWittVector hN, S.lamEqWittVector hN', S.lamEqWittVector (hN.sup hN'), S.lamEqWittVector (leLowIff hN inf_le_left)]
      exact wittVectorIdentity_15 S ok.pf hN hN'
    · exact S.lamIdentity_40 ok hN hN'
    · rw [boxMidIdentityEq, sup_comm, inf_comm]
      exact S.lamIdentity_40 ok hN' hN
    · exact S.lamIdentity_57 ok hN hN'
  hMatrixEqBot N N' hN hN' := by rw [S.lamEqWittVector hN, S.lamEqWittVector hN', matrixEqMeasurePrime_2 S ok.pf hN hN']
  matrixEqMul_10 _ _ := S.matrixEqMul_10 ok
  matrixEqTop _ _ := S.matrixEqTop ok

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
