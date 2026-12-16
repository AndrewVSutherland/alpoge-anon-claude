module

public import P.AbcPolynomialMethod.WittCellGeometry.VolumeIdentity
public import P.ResidueGeometry.AdaptedBases.PrimeZModWittVectorStabData
import P.ResidueGeometry.AdaptedBases.FgSpanSingletonIsCompl
import P.ResidueGeometry.AdaptedBases.MeasurableSpace
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.FEqSubMembership

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}

def submoduleZMod_57 (z : σ → ℤ) (E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)) : σ × Bool → MixedSampleSpace → ZMod (p ^ n)
  | (β, false) => E (β, false) + (z β : ZMod (p ^ n)) • E (β, true)
  | (β, true) => E (β, true)
def submoduleZMod_56 (n : ℕ) (j : σ → ℕ) (s t : σ → ℝ≥0) : (σ × Bool) × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = j q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def fractionRingSubring (ζ : Ultralimits.BotStepLinesCases W n) (j : σ → ℕ) (E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)) (z : σ → ℤ)
    (s t : σ → ℝ≥0) : W.M.F :=
  ζ (submoduleZMod_57 z E) (submoduleZMod_56 n j s t)
private theorem submoduleZModIdentity_27 (z : σ → ℤ) (s t : σ → ℝ≥0) :
    fractionRingSubring ζ j E z s t = ζ (submoduleZMod_57 z E) (submoduleZMod_56 n j s t) := rfl
structure CardSubMembershipCondition (ζ : Ultralimits.BotStepLinesCases W n) (κ : ℝ) (j : σ → ℕ) (E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)) where
  ex : ValuationSubringMvPolynomial ζ κ
  lt : ∀ β, j β < n
  valuationIdentity_2 : IsUniformLocal fun ω α => E α ω
  b : SubmoduleZModSubfieldModulesData ζ κ j E

theorem submoduleSubfield_44 {m : ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (X : SubfieldActSubgroupZModModulesData m Ω κ) :
    L2Filtration.IsOpposite (X.ζ (isHomogeneousMemAlgebraMap (basisVec 1) (m + 1))) (X.ζ (hyp 1 1)) := by
  rw [addEqSpan]
  exact (X.bGt.toSubfieldSubringMassModulesData.spanGt_3 1).topInProof 1
section Plane
variable {m : ℕ}
private theorem spanSubring (v : VectorModPow p m) : ModulesCondition (.span _ {v} : subringInProof_5 p m) :=
  .inl (Submodule.fg_span_singleton _)
private theorem subringInProof_294 (l : ℕ) : ModulesCondition (hyp 1 l : subringInProof_5 p m) := .inr (filterUpwardsEventuallyNeAtTop 1 l)
private theorem submoduleSubfieldMemSubring_2 {l l' : ℕ} (ne : l ≠ l') : basisVec l ∈ (hyp 1 l' : subringInProof_5 p m) :=
  Submodule.subset_span ⟨l, ne, rfl⟩
private theorem isComplSpan_2 (w : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {basisVec 0 + w • basisVec 1} : subringInProof_5 p m) (hyp 1 0) := by
  have c : IsCompl (.span _ {basisVec 0} : subringInProof_5 p m) (hyp 1 0) := isComplSpan 1 0
  have h1 : w • basisVec 1 ∈ (hyp 1 0 : subringInProof_5 p m) := Submodule.smul_mem _ w (submoduleSubfieldMemSubring_2 one_ne_zero)
  refine ⟨Submodule.disjoint_def.2 fun _ hvImpl hv' => ?_, codisjoint_iff.2 (top_unique ?_)⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hvImpl
    have := c.disjoint.le_bot ⟨Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _),
      by simpa using Submodule.sub_mem _ hv' (Submodule.smul_mem _ a h1)⟩
    simp at this; simp [this]
  · rw [← c.sup_eq_top]
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right
    have := Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (basisVec 0 + w • basisVec 1)))
      (Submodule.mem_sup_right (S := (.span _ {basisVec 0 + w • basisVec 1} : subringInProof_5 p m)) h1)
    simpa using this
end Plane

namespace CardSubMembershipCondition
variable (d : CardSubMembershipCondition ζ κ j E)
def prodIdentity_5 (β : σ) (z : ZMod (p ^ (j β + 1))) : MatrixZModCondition W.M := ((d.b.X β).finsuppEqAdd z).map (d.b.logLeNatAbs β)
def uEqToLex (β : σ) : MatrixZModCondition W.M := MatrixZModCondition.map (d.b.logLeNatAbs β) ⟨_, _, submoduleSubfield_44 (d.b.X β)⟩
structure ZIdentityComapBoundClipData (C : MeasurableSpaceMeasureFinCellData (subringInProof σ) (W.M.Sub Unit)) : Prop where
  hCellEqProdIdentity : ∀ β a, C.cell {ω | a ≤ (ω β).1} = (d.prodIdentity_5 β 0).up.step a
  hCellEqProdIdentity_2 : ∀ β a, C.cell {ω | a ≤ -(ω β).1} = (d.prodIdentity_5 β 0).totalDegreeIffEval.step a
  hCellEqStep : ∀ β a, C.cell {ω | a ≤ (ω β).2} = (d.uEqToLex β).up.step a
  hCellEqStep_2 : ∀ β a, C.cell {ω | a ≤ -(ω β).2} = (d.uEqToLex β).totalDegreeIffEval.step a
  comapBound : ∀ S, (∀ β, (d.prodIdentity_5 β 0).MeasurableSetCellCondition S ∧ (d.uEqToLex β).MeasurableSetCellCondition S) → C.MeasurableSetCellCondition S

private abbrev Z (β : σ) (N : subringInProof_5 p (j β)) : W.M.F := isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ N)

private theorem prodIdentityEqSpan (β : σ) (w : ZMod (p ^ (j β + 1))) :
    (d.prodIdentity_5 β w).up = d.Z β (.span _ {basisVec 0 + w • basisVec 1}) := by
  change isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).finsuppEqAdd w).up = _
  rw [SubfieldActSubgroupZModModulesData.algebraMapEqFinrank, addEqSpan]
private theorem prodIdentityEqSpan_2 (β : σ) : (d.prodIdentity_5 β 0).up = d.Z β (.span _ {basisVec 0}) := by
  simp [prodIdentityEqSpan]
private theorem prodIdentityIdentity_3 (β : σ) (w : ZMod (p ^ (j β + 1))) : (d.prodIdentity_5 β w).totalDegreeIffEval = d.Z β (hyp 1 0) := rfl
private theorem spanIdentity_116 (β : σ) : (d.uEqToLex β).up = d.Z β (.span _ {basisVec 1}) := by
  change isHomogeneousInProof (d.b.logLeNatAbs β) ((d.b.X β).ζ (isHomogeneousMemAlgebraMap (basisVec 1) (j β + 1))) = _
  rw [addEqSpan]
private theorem zetaEq (β : σ) : (d.uEqToLex β).totalDegreeIffEval = d.Z β (hyp 1 1) := rfl
private theorem coneMatrixIdentity {β : σ} {A A' N : subringInProof_5 p (j β)} (o : L2Filtration.IsOpposite ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h : L2Filtration.PairingsCancelOnSteps ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    L2Filtration.PairingsCancelOnSteps (d.Z β A) (d.Z β A') (d.Z β N) := by
  refine ((FiniteMassSubmoduleSystem.coneInProof_5 _ _ o).sEqStep _).2 ?_
  rw [FiniteMassSubmoduleSystem.matrixIdentity_43, FiniteMassSubmoduleSystem.matrixIdentity_43]
  exact (o.sEqStep _).1 h
private theorem supportIdentityHA {β β' : σ} (ne : β ≠ β') {A A' : subringInProof_5 p (j β)} {N : subringInProof_5 p (j β')}
    (hA : ModulesCondition A) (hA' : ModulesCondition A') (hN : ModulesCondition N) (o : L2Filtration.IsOpposite (d.Z β A) (d.Z β A')) :
    L2Filtration.PairingsCancelOnSteps (d.Z β A) (d.Z β A') (d.Z β' N) := by
  refine (o.sEqStep _).2 ?_
  rw [matrixIdentity, d.b.supportIdentity β β' A N ne hA hN, matrixIdentity, d.b.supportIdentity β β' A' N ne hA' hN, add_zero]
private theorem prodIdentity_62 {β β' : σ} (ne : β ≠ β') (w : ZMod (p ^ (j β + 1)))
    {N : subringInProof_5 p (j β')} (hN : ModulesCondition N) :
    (d.prodIdentity_5 β w).DifferentiableOnIccCondition (d.Z β' N) := by
  exact d.supportIdentityHA ne (spanSubring _) (subringInProof_294 0) hN (d.prodIdentity_5 β w).topInProof
private theorem prodIdentity_63 (β : σ) (w : ZMod (p ^ (j β + 1))) {N : subringInProof_5 p (j β)} (hN : ModulesCondition N)
    (e : N ≤ hyp 1 0 ∨ basisVec 0 + w • basisVec 1 ∈ N) : (d.prodIdentity_5 β w).DifferentiableOnIccCondition (d.Z β N) := by
  have c := isComplSpan_2 w
  have hZImpl := (d.b.X β).bGt.toSubfieldSubringMassModulesData
  change L2Filtration.PairingsCancelOnSteps (d.prodIdentity_5 β w).up (d.prodIdentity_5 β w).totalDegreeIffEval _
  rw [prodIdentityEqSpan, prodIdentityIdentity_3]
  refine d.coneMatrixIdentity (hZImpl.topInProof (spanSubring _) (subringInProof_294 0) c) ?_
  exact e.elim (fun e => hZImpl.comapBoundHA (Submodule.fg_span_singleton _) (filterUpwardsEventuallyNeAtTop 1 0) c hN (.inr e))
    fun e => hZImpl.comapBoundHA_2 (Submodule.fg_span_singleton _) (filterUpwardsEventuallyNeAtTop 1 0) c hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))
private theorem specIdentity_2 : L2Filtration.TopComapBoundConstData (fun α : σ × Bool => d.Z α.1 (.span _ {basisVec α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat) := by
  refine ⟨fun α => FiniteMassSubmoduleSystem.coneInProof_5 _ _ (((d.b.X α.1).bGt.toSubfieldSubringMassModulesData.spanGt_3 1).topInProof _),
    fun ⟨β, b⟩ ⟨β', b'⟩ => ?_⟩
  have k := (d.b.X β).bGt.toSubfieldSubringMassModulesData.spanGt_3 1
  rcases eq_or_ne β β' with rfl | ne
  · exact ⟨d.coneMatrixIdentity (k.topInProof b.toNat) (k.comapBound _ b'.toNat).1,
      d.coneMatrixIdentity (k.topInProof b.toNat) (k.comapBound _ b'.toNat).2⟩
  · have o := FiniteMassSubmoduleSystem.coneInProof_5 (d.b.φ β) (d.b.logLeNatAbs β Unit) (k.topInProof b.toNat)
    exact ⟨d.supportIdentityHA ne (spanSubring _) (subringInProof_294 _) (spanSubring _) o,
      d.supportIdentityHA ne (spanSubring _) (subringInProof_294 _) (subringInProof_294 _) o⟩
theorem cellIff : ∃ C, d.ZIdentityComapBoundClipData C := by
  obtain ⟨C₀, coord, comapBound⟩ := d.specIdentity_2.cellIff
  let π : (σ × Bool → ℝ) → subringInProof σ := fun q β => (q (β, false), q (β, true))
  have hπ : Measurable π := measurable_pi_iff.2 fun β => by fun_prop
  refine ⟨C₀.comapSubmodule π hπ, fun β a => ?_, fun β a => (coord (β, false) a).2, fun β a => ?_,
    fun β a => (coord (β, true) a).2, fun S hS E hE => comapBound S (fun ⟨β, b⟩ => ?_) _ (hπ hE)⟩
  · rw [prodIdentityEqSpan_2]; exact (coord (β, false) a).1
  · rw [spanIdentity_116]; exact (coord (β, true) a).1
  · cases b
    exacts [by simpa [MatrixZModCondition.MeasurableSetCellCondition, prodIdentityEqSpan_2, prodIdentityIdentity_3] using (hS β).1,
      by simpa [MatrixZModCondition.MeasurableSetCellCondition, spanIdentity_116, zetaEq] using (hS β).2]
def C : MeasurableSpaceMeasureFinCellData (subringInProof σ) (W.M.Sub Unit) := d.cellIff.choose
theorem cellIff_2 : d.ZIdentityComapBoundClipData d.C := d.cellIff.choose_spec
include d in
theorem submoduleZModGt_8 (z : σ → ℤ) : IsUniformLocal fun ω α => submoduleZMod_57 z E α ω := by
  let e : (σ × Bool → ZMod (p ^ n)) ≃ _ :=
    { toFun := fun v α => if α.2 then v α else v α + z α.1 * v (α.1, true)
      invFun := fun v α => if α.2 then v α else v α - z α.1 * v (α.1, true)
      left_inv := fun v => funext fun ⟨β, b⟩ => by cases b <;> simp
      right_inv := fun v => funext fun ⟨β, b⟩ => by cases b <;> simp }
  have h : (fun ω α => submoduleZMod_57 z E α ω) = fun ω => e (fun α => E α ω) := by
    funext ω ⟨β, b⟩; cases b <;> simp [e, submoduleZMod_57]
  rw [h]
  exact ⟨d.valuationIdentity_2.1.imp fun _ hI _ _ h => congrArg e (hI h), fun c => by
    simp only [Equiv.apply_eq_iff_eq_symm_apply]; exact d.valuationIdentity_2.2 _⟩
private theorem submoduleZModIdentity_24 (z : σ → ℤ) (β : σ) (b : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, b) then 1 else 0) :
    fractionRingSubring ζ j E z s t = ζ (fun _ : Unit => submoduleZMod_57 z E (β, b)) (Pi.single ((), ⟨j β, d.lt β⟩) 1) := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  have hw : submoduleZMod_56 n j s t = Pi.single ((β, b), (⟨j β, d.lt β⟩ : Fin n)) 1 := by
    funext ⟨α, i⟩; simp only [submoduleZMod_56, e]
    by_cases h : α = (β, b) <;> simp [Pi.single_apply, h, Fin.ext_iff]
  rw [submoduleZModIdentity_27, hw]
  refine (hz.sub (submoduleZMod_57 z E) ⟨fun _ : Unit => (β, b), fun _ _ _ => rfl⟩ _ (d.submoduleZModGt_8 z)
    fun q hq => ?_).trans ?_
  · rw [Pi.single_apply, if_neg]; rintro rfl; exact hq ⟨(), rfl⟩
  · congr 1; funext ⟨⟨⟩, i⟩; simp [Pi.single_apply]; exact if_congr (and_iff_right rfl) rfl rfl
theorem singleEqProdIdentity_2 (z : σ → ℤ) (β : σ) : fractionRingSubring ζ j E z (Pi.single β 1) 0 = (d.prodIdentity_5 β (z β)).up := by
  have hr : lowDigits p (j β + 1) ((z β : ℤ) : ZMod (p ^ n)) = ((z β : ℤ) : ZMod (p ^ (j β + 1))) := by
    rw [polynomialIdentityEqZMod (d.lt β), map_intCast]
  rw [d.submoduleZModIdentity_24 z β false (s := Pi.single β 1) (t := 0) fun ⟨β', c⟩ => by
    cases c <;> simp [Pi.single_apply], prodIdentityEqSpan, ← addEqSpan, ← hr]
  exact (d.b.zMod_27 β _ ⟨j β, d.lt β⟩ le_rfl).symm
theorem singleIdentity_38 (z : σ → ℤ) (β : σ) : fractionRingSubring ζ j E z 0 (Pi.single β 1) = (d.uEqToLex β).up := by
  rw [d.submoduleZModIdentity_24 z β true (s := 0) (t := Pi.single β 1) fun ⟨β', c⟩ => by
    cases c <;> simp [Pi.single_apply]]
  exact (d.b.pairInProof β ⟨j β, d.lt β⟩ le_rfl).symm
include d in
theorem addIdentity_143 (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    fractionRingSubring ζ j E z (s + s') (t + t') = fractionRingSubring ζ j E z s t ⊞₂ fractionRingSubring ζ j E z s' t' := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [submoduleZModIdentity_27]
  rw [← hz.add _ _ _ (d.submoduleZModGt_8 z)]
  congr 1
  funext q
  simp only [submoduleZMod_56, Pi.add_apply]
  split_ifs <;> simp
include d in
private theorem zetaSmulEq (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    fractionRingSubring ζ j E z (c • s) (c • t) = c • fractionRingSubring ζ j E z s t := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [submoduleZModIdentity_27]
  rw [← hz.smul _ _ _ (d.submoduleZModGt_8 z)]
  congr 1
  funext q
  simp only [submoduleZMod_56, Pi.smul_apply]
  split_ifs <;> simp
private theorem originSum (z : σ → ℤ) {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (d.prodIdentity_5 β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (d.uEqToLex β).up)) (s t : σ → ℝ≥0) :
    P s t (fractionRingSubring ζ j E z s t) := by
  have h0 : fractionRingSubring ζ j E z 0 0 = 0 := by simpa using d.zetaSmulEq z 0 0 0
  have k := Finset.sum_induction (s := Finset.univ)
    (fun β => (Pi.single β (s β), Pi.single β (t β)))
    (fun q => P q.1 q.2 (fractionRingSubring ζ j E z q.1 q.2))
    (fun a b ha hb => by simpa [d.addIdentity_143] using add _ _ _ _ _ _ ha hb) (by simpa [h0] using zero)
    fun β _ => by
      simpa [← Pi.single_smul', ← d.zetaSmulEq, ← d.addIdentity_143, ← d.singleEqProdIdentity_2 z β, ← d.singleIdentity_38 z β]
        using add _ _ _ _ _ _ (left β (s β)) (right β (t β))
  simpa [Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single] using k
theorem lamInProof_4 (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ) {s t : σ → ℝ≥0} (hs : s β = 0) :
    (d.prodIdentity_5 β w).DifferentiableOnIccCondition (fractionRingSubring ζ j E z s t) := by
  have o := (d.prodIdentity_5 β w).topInProof
  refine (o.sEqStep _).2 (d.originSum z
    (P := fun s t y => s β = 0 → RadialMetricAction.IdealIndRenameBindData (d.prodIdentity_5 β w).up (d.prodIdentity_5 β w).totalDegreeIffEval y)
    (fun _ => evalIff_2 _ _) (fun s t y s' t' y' h h' e => ?_) (fun β' c e => ?_)
    (fun β' c _ => .smul ?_ c) s t hs)
  · have e' : s β + s' β = 0 := e
    exact RadialMetricAction.IdealIndRenameBindData.box o (h (add_eq_zero.1 e').1) (h' (add_eq_zero.1 e').2)
  · rcases eq_or_ne β β' with rfl | ne
    · simp only [Pi.single_eq_same] at e; subst e; simpa using evalIff_2 _ _
    · exact .smul ((o.sEqStep _).1 (d.prodIdentity_62 ne w (spanSubring _))) c
  · refine (o.sEqStep _).1 ?_
    rw [spanIdentity_116]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.prodIdentity_63 β w (spanSubring _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (submoduleSubfieldMemSubring_2 one_ne_zero)))
    · exact d.prodIdentity_62 ne w (spanSubring _)
theorem prodIdentity_15 {β β' : σ} (h : β ≠ β') (w w') :
    (d.prodIdentity_5 β w).DifferentiableOnIccCondition (d.prodIdentity_5 β' w').up ∧ (d.prodIdentity_5 β w).DifferentiableOnIccCondition (d.prodIdentity_5 β' w').totalDegreeIffEval := by
  rw [prodIdentityEqSpan, prodIdentityIdentity_3]
  exact ⟨d.prodIdentity_62 h w (spanSubring _), d.prodIdentity_62 h w (subringInProof_294 0)⟩
private theorem containsSpecialLinearIdentity : ∃ f g : σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.subMembership (f β) = (d.prodIdentity_5 β 0).up ∧
      d.C.subMembership (-f β) = (d.prodIdentity_5 β 0).totalDegreeIffEval) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.subMembership (g β) = (d.uEqToLex β).up ∧
      d.C.subMembership (-g β) = (d.uEqToLex β).totalDegreeIffEval := by
  have c := d.cellIff_2
  choose f hf using fun β => MeasurableSetIciMeasureRealComplTheory.fEqSubMembership d.C
    ((measurable_pi_apply β).fst) fun a => ⟨c.hCellEqProdIdentity β a, c.hCellEqProdIdentity_2 β a⟩
  choose g hg using fun β => MeasurableSetIciMeasureRealComplTheory.fEqSubMembership d.C
    ((measurable_pi_apply β).snd) fun a => ⟨c.hCellEqStep β a, c.hCellEqStep_2 β a⟩
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩
private theorem cellEqSpan (β : σ) (a : ℝ) :
    d.C.cell {ω | a ≤ morGt ω β} = (d.Z β (.span _ {basisVec 0} ⊔ .span _ {basisVec 1})).step a ∧
      d.C.cell {ω | a ≤ -morGt ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a := by
  obtain ⟨f, g, h⟩ := d.containsSpecialLinearIdentity
  obtain ⟨⟨hf, f1, f2⟩, hg, g1, g2⟩ := h β
  have disjointCen : Disjoint (.span _ {basisVec 0} : subringInProof_5 p (j β)) (.span _ {basisVec 1}) :=
    (isComplSpan 1 1).disjoint.symm.mono_left
      ((Submodule.span_singleton_le_iff_mem _ _).2 (submoduleSubfieldMemSubring_2 zero_ne_one))
  have e := (Lp.coeFn_add (f β) (g β)).trans (hf.add hg)
  have m : Measurable fun ω : subringInProof σ => morGt ω β := (measurable_pi_apply β).comp measurableMorGt
  refine ⟨(d.C.subMembershipEqCell _ m e a).symm.trans ?_,
    (d.C.subMembershipEqCell _ m.neg ((Lp.coeFn_neg _).trans e.neg) a).symm.trans ?_⟩
  · rw [d.C.subMembershipIdentity, f1, g1, prodIdentityEqSpan_2, spanIdentity_116, ← FiniteMassSubmoduleSystem.coneIdentity,
      (d.b.X β).bGt.modHNEq (spanSubring _) (spanSubring _) disjointCen]
  · rw [neg_add, d.C.subMembershipIdentity, f2, g2, prodIdentityIdentity_3, zetaEq, ← FiniteMassSubmoduleSystem.coneIdentity,
      (d.b.X β).bGt.modHNEq_2 (subringInProof_294 0) (subringInProof_294 1)
        ((isComplSpan 1 1).codisjoint.mono_left
          ((Submodule.span_singleton_le_iff_mem _ _).2 (submoduleSubfieldMemSubring_2 one_ne_zero)))]
theorem prodIdentityCell (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    (d.prodIdentity_5 β w).MeasurableSetCellCondition (d.C.cell (morGt ⁻¹' F)) := by
  refine (d.prodIdentity_5 β w).topInProof.botTop_2.cellMembership d.C measurableMorGt (fun β' a => ?_)
    (fun β' a => ?_) hF <;> simp only [d.cellEqSpan] <;> rcases eq_or_ne β β' with rfl | ne
  exacts [d.prodIdentity_63 β w ((spanSubring _).submoduleEqTop (spanSubring _)) (.inr
      (add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))) a,
    d.prodIdentity_62 ne w ((spanSubring _).submoduleEqTop (spanSubring _)) a,
    d.prodIdentity_63 β w ((subringInProof_294 0).degreeOfLeN (subringInProof_294 1)) (.inl inf_le_left) a,
    d.prodIdentity_62 ne w ((subringInProof_294 0).degreeOfLeN (subringInProof_294 1)) a]
theorem stepEqCell (s t : σ → ℝ≥0) (c : ℝ) :
    (fractionRingSubring ζ j E 0 s t).step c = d.C.cell {ω | c ≤ natDegreeNeEval s t ω} := by
  obtain ⟨f, g, h⟩ := d.containsSpecialLinearIdentity
  obtain ⟨F, hF, e⟩ :=
    d.originSum 0 (P := fun s t y => ∃ F : Lp ℝ 2 d.C.ν, F =ᵐ[d.C.ν] natDegreeNeEval s t ∧ d.C.subMembership F = y)
      ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [natDegreeNeEval]), d.C.subMembershipEqZero⟩
      (fun s t y s' t' y' ⟨F, hF, e⟩ ⟨F', hF', e'⟩ => ⟨F + F', (Lp.coeFn_add F F').trans
        ((hF.add hF').trans (.of_forall fun ω => by
          simp only [natDegreeNeEval, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]; ring)),
        by rw [d.C.subMembershipIdentity, e, e']⟩)
      (fun β c => ⟨(c : ℝ) • f β, (Lp.coeFn_smul _ _).trans (((h β).1.1.const_smul _).trans
        (.of_forall fun ω => by
          rw [natDegreeNeEval, Finset.sum_eq_single β (fun x _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
          simp)), by rw [d.C.subMembershipIdentity_2, (h β).1.2.1]; simp⟩)
      (fun β c => ⟨(c : ℝ) • g β, (Lp.coeFn_smul _ _).trans (((h β).2.1.const_smul _).trans
        (.of_forall fun ω => by
          rw [natDegreeNeEval, Finset.sum_eq_single β (fun x _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
          simp)), by rw [d.C.subMembershipIdentity_2, (h β).2.2.1]⟩) s t
  rw [← e, d.C.subMembershipEqCell F (measurableInProof_4 s t) hF c]
include d in
private theorem singleIdentity_82 (z : σ → ℤ) (β : σ) (c : ℤ) {s t : σ → ℝ≥0} (h : s β ≤ t β) :
    fractionRingSubring ζ j E (z + Pi.single β c) s t = fractionRingSubring ζ j E z s t := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [submoduleZModIdentity_27]
  convert hz.mvPolynomialDvdAeval (submoduleZMod_57 z E) (submoduleZMod_56 n j s t) (β, false) (β, true) 1 c (by simp) isUnit_one
    (d.submoduleZModGt_8 z)
    (fun m => by
      unfold Ultralimits.subMembership
      exact Finset.sum_le_sum fun i _ => by simp only [submoduleZMod_56]; split_ifs <;> simp_all) using 2
  funext ⟨β', b⟩ ω
  rcases eq_or_ne β' β with rfl | ne
  · cases b <;> simp [submoduleZMod_57] <;> ring
  · cases b <;> simp [submoduleZMod_57, ne]
include d in
theorem aevalEqU (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) : fractionRingSubring ζ j E z s t = fractionRingSubring ζ j E 0 s t := by
  have key : ∀ T : Finset σ, fractionRingSubring ζ j E (∑ β ∈ T, Pi.single β (z β)) s t = fractionRingSubring ζ j E 0 s t := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty]
    | insert β T hβ ih => rw [Finset.sum_insert hβ, add_comm, d.singleIdentity_82 _ β _ (h β), ih]
  simpa [Finset.univ_sum_single] using key Finset.univ
include d in
theorem move (z : σ → ℤ) : ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, rank (g S) = rank S) ∧
    ∀ s t c, g ((fractionRingSubring ζ j E 0 s t).step c) = (fractionRingSubring ζ j E z s t).step c := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  have u0 := d.submoduleZModGt_8 0
  have valuationEqOne_12 := d.submoduleZModGt_8 z
  obtain ⟨g, hg⟩ := conj' u0.1 valuationEqOne_12.1 fun c => (u0.2 c).trans (valuationEqOne_12.2 c).symm
  let b : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) W.M := ⟨W.act, W.rank_act⟩
  refine ⟨(subgroupSub_2 b g).1, (subgroupSub_2 b g).2, fun s t c => ?_⟩
  change (g • fractionRingSubring ζ j E 0 s t).step c = _
  have e : (fun α => moveVar g (submoduleZMod_57 0 E α)) = submoduleZMod_57 z E :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  rw [submoduleZModIdentity_27, submoduleZModIdentity_27, hz.zMod_5 _ _ g u0, e]
end CardSubMembershipCondition

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
