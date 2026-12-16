module

public import P.ResidueGeometry.AdaptedBases.ZetaSingleInduction
import P.AbcPolynomialMethod.GeneralPosition.Flat
import P.ResidueGeometry.AdaptedBases.Subring
import P.AbcPolynomialMethod.GeneralPosition.InrEqPow
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}

private theorem stepInProof_16 {Ω L : Type} [MeasurableSpace Ω] [CompleteRankLattice L] (C : MeasurableSpaceMeasureFinCellData Ω L)
    {x x' : L2Filtration L} (o : L2Filtration.IsOpposite x x') (h : ∀ F, MeasurableSet F → L2Filtration.PairingsCancelAt x x' (C.cell F))
    (c : ℝ) : C.MeasurableSetCellCondition (x.step c) := by
  have k : ∀ f : Lp ℝ 2 C.ν, conePairing x (C.subMembership f) + conePairing x' (C.subMembership f) = 0 := fun f => by
    rw [matrixIdentity x, matrixIdentity x']
    exact (o.sEqStep _).1 fun a =>
      h _ ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici)
  refine (C.sEqStep_2 _).2 fun f => ((C.subMembership_10 f).sEqStep x).2 ?_ c
  linarith [k f, k (-f), (C.subMembership_10 f).matrixNonpos x, (C.subMembership_10 f).matrixNonpos x']
namespace CardSubMembershipCondition
open MeasureGeLeExpMulMgfCharFunDualTheory
variable (d : CardSubMembershipCondition ζ κ j E)

private theorem isHomogeneousIdentity_7 (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 0) i)) = ζ E (inrEqPow n (β, false) i) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [valueEqZero_186, valueEqZero_87 h d.valuationIdentity_2, isHomogeneousMemAlgebraMap, Nat.sub_zero, ← Nat.cast_pow, ZMod.natCast_self, zero_smul,
      Submodule.span_zero_singleton, (d.b.X β).bGt.bot]
    exact FiniteMassSubmoduleSystem.coneEqZero _ _
  · have := d.b.zMod_27 β 0 ⟨i, (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)⟩
      (Nat.le_of_succ_le_succ hi)
    simp only [lowDigits, ZMod.val_zero, Nat.cast_zero, zero_smul, add_zero] at this
    exact this.trans (addEqSingle h d.valuationIdentity_2 (β, false) ⟨i, _⟩).symm
private theorem isHomogeneousEqAdd_2 (β : σ) {i : ℕ} (hi : i ≤ j β) :
    isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 1) (i + 1))) = ζ E (inrEqPow n (β, true) (i + 1)) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  exact (d.b.pairInProof β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (addEqSingle h d.valuationIdentity_2 (β, true) ⟨i, _⟩).symm
private theorem prodIdentityEqSpan (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.prodIdentity_5 β z).up = isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 0 + z • basisVec 1) (j β + 1))) :=
  congrArg (isHomogeneousInProof (d.b.logLeNatAbs β)) ((d.b.X β).algebraMapEqFinrank z)
private theorem prodIdentityEqSpan_2 (β : σ) :
    (d.prodIdentity_5 β 0).up = isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 0) (j β + 1))) := by
  rw [prodIdentityEqSpan, zero_smul, add_zero]
private def mvPolynomialInProof_3 : σ × Bool → MatrixZModCondition W.M
  | (β, false) => d.prodIdentity_5 β 0
  | (β, true) => d.uEqToLex β

private def subringMvPolynomial_2 : MeasurableSpaceMeasureFinCellData (σ × Bool → ℝ) (W.M.Sub Unit) := d.C.comapSubmodule (flat σ) (flat σ).measurable

private theorem univLeAdd : ∃ f : σ × Bool → Lp ℝ 2 d.subringMvPolynomial_2.ν,
    (∀ q, f q =ᵐ[d.subringMvPolynomial_2.ν] fun x => x q) ∧ ∀ q, d.subringMvPolynomial_2.subMembership (f q) = ζ E (inrEqPow n q (j q.1 + 1)) := by
  have cells : ∀ q a, d.subringMvPolynomial_2.cell {x | a ≤ x q} = (ζ E (inrEqPow n q (j q.1 + 1))).step a := by
    rintro ⟨β, _ | _⟩ a
    · rw [← d.isHomogeneousIdentity_7 β le_rfl, ← d.prodIdentityEqSpan_2]
      exact d.cellIff_2.hCellEqProdIdentity β a
    · rw [← d.isHomogeneousEqAdd_2 β le_rfl]
      exact d.cellIff_2.hCellEqStep β a
  have mem : ∀ q, MemLp (fun x : σ × Bool → ℝ => x q) 2 d.subringMvPolynomial_2.ν := fun q =>
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply q).aemeasurable).1
      ((L2Filtration.measureExtOfIciEq _ fun a =>
        (map_measureReal_apply (measurable_pi_apply q) measurableSet_Ici).trans
        ((d.subringMvPolynomial_2.hCellEqReal _ (measurable_pi_apply q measurableSet_Ici)).symm.trans
          (congrArg val (cells q a)))) ▸ L2Filtration.memLpInProof _)
  exact ⟨fun q => (mem q).toLp _, fun q => (mem q).coeFn_toLp, fun q => L2Filtration.ext (funext fun a =>
    (d.subringMvPolynomial_2.subMembershipEqCell _ (measurable_pi_apply q) (mem q).coeFn_toLp a).trans (cells q a))⟩
include d in
private theorem spanGtAdd_2 (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    SubMatrixLowRelEqCases (b • ζ E w ⊞₂ boxSum Finset.univ fun q => a q • ζ E (inrEqPow n q (j q.1 + 1))) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  simpa [h.add _ _ _ d.valuationIdentity_2, h.smul _ _ _ d.valuationIdentity_2, sumEqSpan_2 h d.valuationIdentity_2] using
    d.ex.normal E (b • w + ∑ q, a q • inrEqPow n q (j q.1 + 1)) d.valuationIdentity_2
include d in
private theorem matrixEqAdd_18 (q q' : σ × Bool) :
    conePairing (ζ E (inrEqPow n q (j q.1 + 1))) (ζ E (inrEqPow n q' (j q'.1 + 1))) =
    if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rw [matrixEqMin_7 h d.valuationIdentity_2 q q' (d.lt q.1) (d.lt q'.1)]
  split_ifs with e <;> simp [e]
private theorem measureIdentity_48 :
    d.subringMvPolynomial_2.ν = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  obtain ⟨f, hf, hx⟩ := d.univLeAdd
  rw [measureIdentity_21 d.subringMvPolynomial_2 hf hx (fun a => by simpa using d.spanGtAdd_2 0 a 0)
    fun q q' e => by rw [d.matrixEqAdd_18, if_neg e]]
  simp only [← matrixEqPow, d.matrixEqAdd_18, if_true]
theorem castGtNeSec : d.C.ν = existsCastSubmatrix j κ := by
  rw [← (flat σ).map_symm_map (μ := existsCastSubmatrix j κ), flatEqMeasure, ← d.measureIdentity_48]
  exact (flat σ).map_symm_map.symm
theorem singleIdentity_26 (β : σ) (c : ℝ) (F : Set (σ → ℝ)) (hF : MeasurableSet F) :
    (fractionRingSubring ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c =
      (fractionRingSubring ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (morGt ⁻¹' F) ⊔
        (fractionRingSubring ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (morGt ⁻¹' F)ᶜ := by
  rw [d.singleEqProdIdentity_2]
  exact stepInProof_16 (d.C.comapSubmodule morGt measurableMorGt) (d.prodIdentity_5 β _).topInProof
    (fun _ => d.prodIdentityCell β _) c F hF
def addSubmonoidGerm (β : σ) : W.M.F :=
  isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 0) (j β)) ⊞₂ (d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 1) 1))
private theorem isHomogeneousIdentity_10 (β : σ) : d.addSubmonoidGerm β = isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (subringInProof_141 p (j β))) := by
  rw [addSubmonoidGerm, subringIdentity_16 (d.b.X β).bGt.toSubfieldSubringMassModulesData]
theorem matrixIdentity_5 (β : σ) : (d.prodIdentity_5 β 0).up ⊞₂ (d.prodIdentity_5 β (p ^ j β)).up = d.addSubmonoidGerm β ⊞₂ (d.prodIdentity_5 β 0).up := by
  rw [prodIdentityEqSpan_2, prodIdentityEqSpan, isHomogeneousIdentity_10, ← FiniteMassSubmoduleSystem.coneIdentity, ← FiniteMassSubmoduleSystem.coneIdentity, zModEqSubring (d.b.X β).bGt.toSubfieldSubringMassModulesData]
private theorem isHomogeneousInProof_42 (β β' : σ) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    L2Filtration.PairingsCancelOnSteps (isHomogeneousInProof (d.b.logLeNatAbs β') ((d.b.X β').ζ (isHomogeneousMemAlgebraMap (basisVec l) (j β' + 1))))
      (isHomogeneousInProof (d.b.logLeNatAbs β') ((d.b.X β').ζ (hyp 1 l))) (d.addSubmonoidGerm β) := by
  have bGt := (d.b.X β').bGt.toSubfieldSubringMassModulesData
  have o : L2Filtration.IsOpposite ((d.b.X β').ζ (isHomogeneousMemAlgebraMap (basisVec l) (j β' + 1))) ((d.b.X β').ζ (hyp 1 l)) :=
    addEqSpan (p := p) (basisVec l) ▸ (bGt.spanGt_3 1).topInProof l
  rw [isHomogeneousIdentity_10]
  rcases eq_or_ne β β' with rfl | ne
  · exact FiniteMassSubmoduleSystem.coneInProof_4 _ _ o (subringInProof_149 bGt hl)
  · refine ((FiniteMassSubmoduleSystem.coneInProof_5 _ _ o).sEqStep _).2 ?_
    rw [d.b.supportIdentity β β' _ _ ne (.inl subringInProof_167) (.inl (submoduleFgSpanSingleton _ _)),
      d.b.supportIdentity β β' _ _ ne (.inl subringInProof_167) (.inr (filterUpwardsEventuallyNeAtTop _ _)), add_zero]
theorem stepInProof_10 (β : σ) (a : ℝ) : d.C.MeasurableSetCellCondition ((d.addSubmonoidGerm β).step a) :=
  d.cellIff_2.comapBound _ fun β' =>
    ⟨by rw [MatrixZModCondition.MeasurableSetCellCondition, prodIdentityEqSpan_2]; exact d.isHomogeneousInProof_42 β β' (.inl rfl) a,
      d.isHomogeneousInProof_42 β β' (.inr rfl) a⟩
private def cellInProof_4 (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  inrEqPow n (β, false) (j β) + inrEqPow n (β, true) 1 + inrEqPow n (β, false) (j β + 1)

private theorem prodIdentityIdentity_2 (β : σ) : d.addSubmonoidGerm β ⊞₂ (d.prodIdentity_5 β 0).up = ζ E (cellInProof_4 n j β) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rw [cellInProof_4, h.add _ _ _ d.valuationIdentity_2, h.add _ _ _ d.valuationIdentity_2, ← d.isHomogeneousIdentity_7 β (Nat.le_succ _),
    ← d.isHomogeneousIdentity_7 β le_rfl, ← d.isHomogeneousEqAdd_2 β (Nat.zero_le _), addSubmonoidGerm, d.prodIdentityEqSpan_2]
  exact congrArg (· ⊞₂ _) (FiniteMassSubmoduleSystem.coneIdentity _ _ _ _)
private theorem stepInProof (β : σ) (a : ℝ) : d.subringMvPolynomial_2.MeasurableSetCellCondition ((ζ E (cellInProof_4 n j β)).step a) :=
    fun F hF => by
  refine ((d.C.sEqStep_2 _).2 fun f => ?_) _ ((flat σ).measurable hF)
  rw [← d.prodIdentityIdentity_2]
  refine (d.C.subMembership_10 f).stepInProof (fun b => (d.C.sEqStep_2 _).1 (d.stepInProof_10 β b) f)
    (fun b => ?_) a
  rw [← d.cellIff_2.hCellEqProdIdentity]
  exact (d.C.sEqStep_2 _).1
    (d.C.cellInProof_2 (measurableSet_le measurable_const (by fun_prop))) f
private def singleInProof_12 (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem singleEqAdd_5 (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, singleInProof_12 j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp [singleInProof_12, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  field_simp
  ring
include d in
private theorem matrixEqMin_11 (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) :
    conePairing (ζ E (inrEqPow n q i)) (ζ E (cellInProof_4 n j β)) = (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) +
      (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
      if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  have := d.lt β
  rw [cellInProof_4, matrixIdentity_232 h d.valuationIdentity_2, matrixIdentity_232 h d.valuationIdentity_2, matrixEqMin_7 h d.valuationIdentity_2 _ _ hi this.le,
    matrixEqMin_7 h d.valuationIdentity_2 _ _ hi (by omega), matrixEqMin_7 h d.valuationIdentity_2 _ _ hi this]
include d in
private theorem matrixEqSingle_2 (β : σ) (q : σ × Bool) :
    conePairing (ζ E (inrEqPow n q (j q.1 + 1))) (ζ E (cellInProof_4 n j β)) = singleInProof_12 j β q * ((j q.1 + 1) * κ) := by
  rw [d.matrixEqMin_11 β q (d.lt q.1)]
  rcases q with ⟨β', _ | _⟩ <;> by_cases e : β' = β
  all_goals first | (subst e; simp [singleInProof_12] <;> field_simp <;> ring) | simp [singleInProof_12, e, Pi.single_apply]
include d in
private theorem powEqAdd_12 (β : σ) : radius (ζ E (cellInProof_4 n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  have := d.lt β
  rw [← matrixEqPow]
  nth_rw 2 [cellInProof_4]
  rw [matrixIdentity_232 h d.valuationIdentity_2, matrixIdentity_232 h d.valuationIdentity_2, matrixIdentity, d.matrixEqMin_11 β _ this.le, matrixIdentity,
    d.matrixEqMin_11 β _ (by omega), matrixIdentity, d.matrixEqMin_11 β _ this]
  simp
  ring
private theorem singleEqAdd_3 (β : σ) :
    ∑ q, singleInProof_12 j β q ^ 2 * ((j q.1 + 1) * κ) = (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  rw [Fintype.sum_eq_add (β, false) (β, true) (by simp) fun q hq => by
    simp [singleInProof_12, Pi.single_apply, hq.1, hq.2]]
  simp [singleInProof_12]
  field_simp
  ring
theorem cellLeExp (β : σ) (A : Set (subringInProof σ)) (a a' s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') :
    rank (d.C.cell A ⊓ (fractionRingSubring ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  have hκ := d.ex.pos
  have hj : (j β : ℝ) / (j β + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  obtain ⟨f, hf, hx⟩ := d.univLeAdd
  obtain ⟨μ, _, fst, measurableSetReal, law⟩ := sumEqGaussianReal d.subringMvPolynomial_2 hf hx (d.stepInProof β) (d.spanGtAdd_2 _)
  have hA' := (flat σ).symm.measurable hA
  have pre : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have key := realLeExp μ (v := fun q => (j q.1 + 1) * κ) (r := singleInProof_12 j β)
    (N := (4 * j β + 2) * κ) (w := 2 * κ) (fun q => by positivity)
    (by rw [singleEqAdd_3]; exact sub_le_self _ (by positivity)) (by positivity)
    (by rw [singleEqAdd_3]; nlinarith [mul_le_mul_of_nonneg_left hj hκ.le]) (fun c b => by
      rw [law, d.powEqAdd_12]
      congr 2
      simp [d.matrixEqAdd_18, d.matrixEqSingle_2, mul_ite, _root_.sq]) hA' hs (a := a + a')
    fun q hq => by rw [singleEqAdd_5]; exact (h _ hq).2
  rw [← FiniteMassSubmoduleSystem.subCardEq]
  refine le_trans (L2Filtration.strictMonotoneLe (le_inf (inf_le_left.trans (congrArg d.C.cell pre).ge) ?_))
    ((measurableSetReal _ _ hA').symm.le.trans (key.trans_eq ?_))
  · rw [d.singleEqProdIdentity_2, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, ← d.prodIdentityIdentity_2, ← d.matrixIdentity_5]
    refine le_trans (inf_le_inf_right _ ?_) (L2Filtration.stepBoundInProof_3 _ _ a a')
    rw [← d.cellIff_2.hCellEqProdIdentity]
    exact d.C.cellBound hA (measurableSet_le measurable_const (by fun_prop))
      (ae_of_all _ fun ω hω => (h ω hω).1)
  · rw [fst, show 2 * (2 * κ) = 4 * κ by ring]
    exact congrArg _ ((map_measureReal_apply (flat σ).measurable hA').trans (congrArg _ pre))
def aMemIntermediateField : MatrixMvPolynomialMatrixZeroLocus p W.M j κ where
  C := d.C
  law := d.castGtNeSec
  Y z s t := (fractionRingSubring ζ j E z s t).step
  oneIdentity_7 := d.stepEqCell
  fix z _ _ c h := congrArg (fun x : W.M.F => x.step c) (d.aevalEqU z h)
  move := d.move
  singleIdentity_26 := d.singleIdentity_26
  meet := d.cellLeExp
end CardSubMembershipCondition

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
