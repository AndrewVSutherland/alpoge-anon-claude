module

public import P.AbcPolynomialMethod.GeneralPosition.AMemIntermediateField
public import P.AbcPolynomialMethod.GeneralPosition.GeneralPosition
public import P.AbcPolynomialMethod.GeneralPosition.IhAtom

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n}
  {κ : ℝ}

private def elimInr_62 (n : ℕ) :
    FamElimInrDepNilData n → PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)
  | none => PrimePowerModules.WittCoordinatePolynomials.elimInr_5 n
  | some q => PrimePowerModules.WittCoordinatePolynomials.elimInr_10 q

private theorem elimInrEqSubmatrixIdentity (β : FamElimInrDepNilData n) : (elimInr_62 n β).1 = (β.submatrixIdentity, β.matrixDep) := by
  cases β <;> rfl
private theorem bijectiveElimInr (n : ℕ) : Function.Bijective (elimInr_62 n) := by
  refine ⟨fun a b h => ?_, fun ⟨⟨l, k⟩, hk⟩ => ?_⟩
  · have h' := congrArg Subtype.val h
    rw [elimInrEqSubmatrixIdentity, elimInrEqSubmatrixIdentity] at h'
    rcases a with _ | ⟨a, i⟩ <;> rcases b with _ | ⟨b, k⟩ <;>
      simp_all [FamElimInrDepNilData.submatrixIdentity, FamElimInrDepNilData.matrixDep, Fin.ext_iff, Prod.ext_iff] <;> omega
  by_cases hl : l = 6
  · subst hl
    obtain rfl : k = 0 := by simpa [PrimePowerModules.WittCoordinatePolynomials.depInProof_17] using hk
    exact ⟨none, rfl⟩
  exact ⟨some (⟨l, Fin.lt_last_iff_ne_last.2 hl⟩,
    ⟨k, by simpa [PrimePowerModules.WittCoordinatePolynomials.depInProof_17, hl] using hk⟩),
    Subtype.ext (by rw [elimInrEqSubmatrixIdentity]; rfl)⟩
theorem isLeftIff (n : ℕ) :
    ∃ e : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) ≃ FamElimInrDepNilData n,
    ∀ β, (e β).submatrixIdentity = β.1.1 ∧ (e β).matrixDep = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (bijectiveElimInr n)).symm, fun β => ?_⟩
  have h := elimInrEqSubmatrixIdentity ((Equiv.ofBijective _ (bijectiveElimInr n)).symm β)
  rw [Equiv.ofBijective_apply_symm_apply _ (bijectiveElimInr n)] at h
  exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
def comapAlgebraMap_2 (n : ℕ) : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) ≃ FamElimInrDepNilData n :=
  (isLeftIff n).choose
theorem eqvInProof_18 (β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) :
    (comapAlgebraMap_2 n β).submatrixIdentity = β.1.1 :=
  ((isLeftIff n).choose_spec β).1
theorem matrixDepIdentity_5 (β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) :
    (comapAlgebraMap_2 n β).matrixDep = β.1.2 :=
  ((isLeftIff n).choose_spec β).2
def elimInrSubmodule (E : matrixInProof_2 n → MixedSampleSpace → ZMod (p ^ n)) :
    PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) × Bool → MixedSampleSpace → ZMod (p ^ n) :=
  fun q => E (comapAlgebraMap_2 n q.1, q.2)
private def elimInrMatrix (n : ℕ) :
    PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) × Bool ≃ matrixInProof_2 n :=
  (comapAlgebraMap_2 n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem arrowCongrEquivGt {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (i : τ ≃ σ) {E : σ → MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal fun ω α => E α ω) :
    IsUniformLocal fun ω α => E (i α) ω :=
  h.comp (uniqueApplySymmApply (i.symm.arrowCongr (Equiv.refl _)))
theorem elimInrFIffGt {E : matrixInProof_2 n → MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal fun ω α => E α ω) :
    IsUniformLocal fun ω α => elimInrSubmodule E α ω :=
  arrowCongrEquivGt (elimInrMatrix n) h
theorem fIffLtN (hn : 0 < n) (β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) :
    fIff _ β < n := by
  show β.1.2 < n
  have h := β.2
  unfold PrimePowerModules.WittCoordinatePolynomials.depInProof_17 at h
  split_ifs at h <;> omega
theorem subLeRexp (hn : 0 < n) (l : Fin 7) :
    ∃ β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  show 0 < PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n l
  unfold PrimePowerModules.WittCoordinatePolynomials.depInProof_17
  split_ifs <;> omega
theorem memFilterMemUniv (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) :
    (aevalEqZero_3 (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := subLeRexp hn l
  exact ⟨β, by simp [aevalEqZero_3, hl]⟩
private theorem depIdentity_3 (T : Finset (Fin 7)) :
    subgroupEquivEval n T = (aevalEqZero_3 (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) T).card := by
  unfold subgroupEquivEval aevalEqZero_3
  refine Finset.card_equiv (comapAlgebraMap_2 n).symm fun β => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← eqvInProof_18 ((comapAlgebraMap_2 n).symm β), Equiv.apply_symm_apply]
section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CompleteRankLattice L] (C : MeasurableSpaceMeasureFinCellData Ω L) {F : B → Set Ω}

variable [Fintype B]

private theorem cellIff_6 [Nonempty B] {q : B → Ω → Prop} (hq : ∀ β, MeasurableSet {ω | q β ω})
    {S : L} : S ≤ C.cell {ω | ∀ β, q β ω} ↔ ∀ β, S ≤ C.cell {ω | q β ω} := by
  obtain ⟨e, he⟩ := exists_surjective_nat B
  rw [Set.ofPred_forall, ← he.iInter_comp, C.cellIdentity fun k => hq (e k), le_iInf_iff, he.forall]
private theorem cellIff_7 [Nonempty B] {q : B → Ω → Prop} (hq : ∀ β, MeasurableSet {ω | q β ω})
    {S : L} : C.cell {ω | ∃ β, q β ω} ≤ S ↔ ∀ β, C.cell {ω | q β ω} ≤ S := by
  obtain ⟨e, he⟩ := exists_surjective_nat B
  rw [Set.ofPred_exists, ← he.iUnion_comp, C.cellIdentity_2 fun k => hq (e k), iSup_le_iff, he.forall]
end Finite

section SubgroupCoreConditionCondition
variable (β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n))
  (ω : subringInProof (PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)))

private theorem singleIdentity_101 :
    (Pi.single (comapAlgebraMap_2 n β) 1 : FamElimInrDepNilData n → ℝ≥0) ∘ comapAlgebraMap_2 n = Pi.single β 1 := by
  funext γ
  simp [Pi.single_apply, (comapAlgebraMap_2 n).injective.eq_iff]
private theorem singleIdentity_37 : natDegreeNeEval (Pi.single β 1) (Pi.single β 1) ω = morGt ω β := by
  rw [natDegreeNeEval, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp [morGt]
private theorem singleIdentity_35 : natDegreeNeEval 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [natDegreeNeEval, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp
private theorem mvPolynomialEqSum_4 : natDegreeNeEval 0 1 ω = ∑ β, (ω β).2 := by
  simp [natDegreeNeEval]
end SubgroupCoreConditionCondition

variable {E : matrixInProof_2 n → MixedSampleSpace → ZMod (p ^ n)}
  (d : CardSubMembershipCondition ζ κ (fIff (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) (elimInrSubmodule E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem finrankIdentityIdentity_16 (y : Pt (ZMod (p ^ n))) (E : matrixInProof_2 n → MixedSampleSpace → ZMod (p ^ n)) :
    finrankIdentity y E ∘ elimInrMatrix n = submoduleZMod_57 (fun β => ((y β.1.1).val : ℤ)) (elimInrSubmodule E) := by
  funext ⟨β, b⟩
  cases b <;> simp [finrankIdentity, submoduleZMod_57, elimInrSubmodule, elimInrMatrix, eqvInProof_18]
include d in
theorem mulIdentity_166 (x : DepTightData (Pt (ZMod (p ^ n))) n) : prodGt_2 ζ E σ x =
    d.aMemIntermediateField.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ comapAlgebraMap_2 n) (x.t ∘ comapAlgebraMap_2 n) (x.β * σ) := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  refine congrArg (fun y : W.M.F => y.step (x.β * σ)) (Eq.trans ?_ (zeta.sub _
    (elimInrMatrix n).symm.toEmbedding _ (d.submoduleZModGt_8 _) fun q hq => (hq ⟨elimInrMatrix n q.1, by simp⟩).elim).symm)
  congr 1
  · rw [Equiv.coe_toEmbedding, ← finrankIdentityIdentity_16 x.y E, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id]
  · funext ⟨⟨β, b⟩, k⟩
    simp [wt, submoduleZMod_56, elimInrMatrix, fIff, ← matrixDepIdentity_5]
private theorem cellIdentity_3 (s t : FamElimInrDepNilData n → ℝ≥0) (c : ℝ) :
    prodGt_2 ζ E σ ⟨0, s, t, c⟩ = d.aMemIntermediateField.C.cell {ω | c * σ ≤ natDegreeNeEval (s ∘ comapAlgebraMap_2 n) (t ∘ comapAlgebraMap_2 n) ω} := by
  rw [mulIdentity_166 d, ← d.aMemIntermediateField.oneIdentity_7]
  congr 1
  funext β
  simp
private theorem integralIdentityEqCell (β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n))
    (α : ℝ) :
    prodGt_2 ζ E σ (UltrafilterTendstoAtTopRepData.integralIdentity n (comapAlgebraMap_2 n β) α) = d.aMemIntermediateField.C.cell {ω | α * σ ≤ morGt ω β} := by
  rw [UltrafilterTendstoAtTopRepData.integralIdentity, cellIdentity_3 d, singleIdentity_101]
  simp only [singleIdentity_37]
private theorem singleEqCell (β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) :
    prodGt_2 ζ E σ ⟨0, 0, Pi.single (comapAlgebraMap_2 n β) 1, 0⟩ = d.aMemIntermediateField.C.cell {ω | 0 ≤ (ω β).2} := by
  rw [cellIdentity_3 d, singleIdentity_101]
  simp only [Pi.zero_comp, zero_mul, singleIdentity_35]
private theorem measurableSetBound_3 (β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n))
    (a : ℝ) :
    MeasurableSet {ω : subringInProof _ | a ≤ morGt ω β} :=
  measurableSet_le measurable_const (by unfold morGt; fun_prop)
private theorem measurableSetBound_4 (β : PrimePowerModules.WittCoordinatePolynomials.elimInr (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n)) :
    MeasurableSet {ω : subringInProof _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
variable {σ} {s : UltrafilterTendstoAtTopRepData} {P : IdealIndRenameBindData} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
  (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem depInProof_25 : (s.M n).eval (prodGt_2 ζ E σ) = d.aMemIntermediateField.M P := by
  have key : ∀ β, prodGt_2 ζ E σ (UltrafilterTendstoAtTopRepData.integralIdentity n (comapAlgebraMap_2 n β) s.A) ⊓ prodGt_2 ζ E σ
      ⟨0, 0, Pi.single (comapAlgebraMap_2 n β) 1, 0⟩ =
      d.aMemIntermediateField.C.cell {ω | P.A ≤ morGt ω β ∧ 0 ≤ (ω β).2} := fun β => by
    rw [integralIdentityEqCell d, singleEqCell d, ← d.aMemIntermediateField.C.hCellIdentity _ _ (measurableSetBound_3 β _) (measurableSetBound_4 β), hA]
    rfl
  have := (comapAlgebraMap_2 n).nonempty
  refine eq_of_forall_le_iff fun S => ?_
  unfold MatrixMvPolynomialMatrixZeroLocus.M IdealIndRenameBindData.subringInProof_28
  rw [cellIff_6 _ ?_]
  · simp only [UltrafilterTendstoAtTopRepData.M, submoduleInProof_6.submoduleIffEval_2, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ,
      true_implies, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity, ← key]
    refine ⟨fun h β => h.2 _, fun h => ⟨?_, fun b => ?_⟩⟩
    · simpa only [Equiv.apply_symm_apply] using (le_inf_iff.1 (h ((comapAlgebraMap_2 n).symm none))).1
    · simpa only [Equiv.apply_symm_apply] using h ((comapAlgebraMap_2 n).symm b)
  exact fun β => (measurableSetBound_3 β _).inter (measurableSetBound_4 β)
include hA hN hΔ
theorem depInProof_24 : (s.idealMvPowerSeries n).eval (prodGt_2 ζ E σ) = d.aMemIntermediateField.idealMvPowerSeries P := by
  have := (comapAlgebraMap_2 n).nonempty
  have hCutEqMin : prodGt_2 ζ E σ (s.aevalEqRange n 1 1) = d.aMemIntermediateField.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    rw [UltrafilterTendstoAtTopRepData.aevalEqRange, cellIdentity_3 d, hN, one_mul]
    congr 1; ext ω; simp [natDegreeNeEval]
  have hvol : ∀ β, prodGt_2 ζ E σ (UltrafilterTendstoAtTopRepData.integralIdentity n (comapAlgebraMap_2 n β) (s.A + s.ε * s.N)) =
      d.aMemIntermediateField.C.cell {ω | P.A + P.Δ ≤ morGt ω β} := fun β => by
    rw [integralIdentityEqCell d, hΔ, hA, hN, show (s.A + s.ε * s.N) * σ = s.A * σ + s.ε * (s.N * σ) by ring]
  rw [UltrafilterTendstoAtTopRepData.idealMvPowerSeries, submoduleInProof_6.evalIdentity_20, depInProof_25 d hA, MatrixMvPolynomialMatrixZeroLocus.idealMvPowerSeries, IdealIndRenameBindData.subringInProof_50,
    d.aMemIntermediateField.C.hCellIdentity _ _ P.measurableSetSubring (.union ?_ ?_), d.aMemIntermediateField.C.hCellIdentity_2 _ _ ?_ ?_]
  · refine congrArg₂ (· ⊓ ·) rfl (eq_of_forall_ge_iff fun S => ?_)
    rw [submoduleInProof_6.submoduleIffEval, sup_le_iff, cellIff_7 _ fun β => measurableSetBound_3 β (P.A + P.Δ)]
    simp only [submoduleInProof_6.atomIdentity, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, true_implies,
      hCutEqMin, ← hvol]
    refine and_comm.trans (and_congr_left' ⟨fun h β => h _, fun h b => ?_⟩)
    simpa only [Equiv.apply_symm_apply] using h ((comapAlgebraMap_2 n).symm b)
  all_goals first
    | exact measurableSet_le measurable_const (by fun_prop)
    | (rw [Set.ofPred_exists]; exact .iUnion fun β => measurableSetBound_3 β _)
theorem depIdentity_7 (z : Pt (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) :
    (s.S n (.t z T θ)).eval (prodGt_2 ζ E σ) =
    d.aMemIntermediateField.M P ⊓ d.aMemIntermediateField.Y (fun β => ((z β.1.1).val : ℤ)) (aevalIdentity_3 (aevalEqZero_3 _ T)) 0
      ((aevalEqZero_3 (PrimePowerModules.WittCoordinatePolynomials.depInProof_17 n) T).card * P.A - θ * P.N) ⊔ d.aMemIntermediateField.idealMvPowerSeries P := by
  rw [UltrafilterTendstoAtTopRepData.S, submoduleInProof_6.evalIdentity_23, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity, depInProof_25 d hA, depInProof_24 d hA hN hΔ,
    UltrafilterTendstoAtTopRepData.isOpenMemTarget, mulIdentity_166 d]
  refine congrArg (d.aMemIntermediateField.M P ⊓ · ⊔ d.aMemIntermediateField.idealMvPowerSeries P) ?_
  congr 1 <;> first
    | rfl
    | (funext β; simp [aevalIdentity_3, aevalEqZero_3, eqvInProof_18])
    | (dsimp only; rw [depIdentity_3, hA, hN]; ring)
theorem valAlgebraMap (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (prodGt_2 ζ E σ) =
    d.aMemIntermediateField.M P ⊓ d.aMemIntermediateField.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.aMemIntermediateField.idealMvPowerSeries P := by
  rw [UltrafilterTendstoAtTopRepData.S, submoduleInProof_6.evalIdentity_23, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity, depInProof_25 d hA, depInProof_24 d hA hN hΔ,
    UltrafilterTendstoAtTopRepData.aevalEqRange, mulIdentity_166 d]
  refine congrArg (d.aMemIntermediateField.M P ⊓ · ⊔ d.aMemIntermediateField.idealMvPowerSeries P) ?_
  congr 1 <;> first
    | rfl
    | (funext β; simp [eqvInProof_18])
    | (dsimp only; rw [hN]; ring)
end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
