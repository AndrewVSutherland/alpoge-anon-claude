module

public import P.ResidueGeometry.GroupActionModules.MonoidAlgebraMapDomainAdd
import P.ResidueGeometry.GroupActionModules.Low

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

section NameSpanChartKindData

private def dNotMemAdjoin (m i : ℕ) : ℕ := if i ≤ m then i + 2 else 1

private def derivationGtGt_2 (p m : ℕ) (s : Finset ℕ) : subringInProof_5 p m := ⨆ l ∈ s, isHomogeneousMemAlgebraMap (ResidueGeometry.column 1 l) (m + 3 - l)

private def subringInProof_57 (p m : ℕ) : subringInProof_5 p m := derivationGtGt_2 p m (Finset.Ico 2 (m + 3))

omit [Fact p.Prime] in
private theorem submoduleFgBiSup (s : Finset ℕ) : (derivationGtGt_2 p m s).FG :=
  Submodule.fg_biSup _ _ fun _ _ => Submodule.fg_span_singleton _

omit [Fact p.Prime] in
private theorem finsuppBound_19 (s : Finset ℕ) :
    derivationGtGt_2 p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ hl))

omit [Fact p.Prime] in
private theorem finsuppMemSupportedLe {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : derivationGtGt_2 p m s ≤ hyp 1 a :=
  (finsuppBound_19 s).trans fun _ hvImpl => subgroupZModIff.2 ((Finsupp.mem_supported' _ _).1 hvImpl a h)

omit [Fact p.Prime] in
private theorem submoduleSubfieldIdentity_13 {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    derivationGtGt_2 p m s = isHomogeneousMemAlgebraMap (basisVec a) (m + 3 - a) ⊔ derivationGtGt_2 p m (s.erase a) := by
  unfold derivationGtGt_2
  conv_lhs => rw [← Finset.insert_erase h]
  rw [Finset.iSup_insert]
  rfl

omit [Fact p.Prime] in
private theorem submoduleSubfieldEqAevalIdentity {i : ℕ} (hi : i ≤ m + 1) (a : VectorModPow p m) :
    isHomogeneousMemAlgebraMap a (m + 3 - (i + 2)) = aevalIdentity_2 (p ^ i • a) := by
  rw [isHomogeneousMemAlgebraMap, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem subringLeFinsupp (i a b : ℕ) :
    (primrecGtUnpair_2 i a b 0 : subringInProof_5 p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [primrecGtUnpair_2, _root_.zero_smul, add_zero]
  refine sup_le ?_ ?_ <;>
    exact (Submodule.span_singleton_le_iff_mem _ _).2
      (nsmul_mem (Finsupp.single_mem_supported _ _ (by simp)) _)

omit [Fact p.Prime] in
private theorem subringEqIco {i : ℕ} (hi : i ≤ m) : subringInProof_57 p m = primrecGtUnpair_2 i (dNotMemAdjoin m i) (dNotMemAdjoin m (i + 1)) 0 ⊔
    derivationGtGt_2 p m (((Finset.Ico 2 (m + 3)).erase (dNotMemAdjoin m i)).erase (dNotMemAdjoin m (i + 1))) := by
  have h0 : dNotMemAdjoin m i = i + 2 := by unfold dNotMemAdjoin; split <;> omega
  rw [subringInProof_57, h0, submoduleSubfieldIdentity_13 (a := i + 2) (Finset.mem_Ico.2 ⟨by omega, by omega⟩),
    submoduleSubfieldEqAevalIdentity (i := i) (by omega), primrecGtUnpair_2, _root_.zero_smul,
    add_zero, sup_assoc]
  congr 1
  rcases Nat.lt_or_ge i m with h | h
  · have h1 : dNotMemAdjoin m (i + 1) = i + 3 := by unfold dNotMemAdjoin; split <;> omega
    rw [h1,
      submoduleSubfieldIdentity_13 (a := i + 3) (Finset.mem_erase.2 ⟨by omega, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩),
      submoduleSubfieldEqAevalIdentity (i := i + 1) (by omega)]
  · have h1 : dNotMemAdjoin m (i + 1) = 1 := by unfold dNotMemAdjoin; split <;> omega
    have e1 : (p ^ (i + 1) • basisVec 1 : VectorModPow p m) = 0 := by
      rw [show i + 1 = m + 1 by omega,     ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))),
        ZMod.natCast_self, _root_.zero_smul]
    have hs : ((Finset.Ico 2 (m + 3)).erase (i + 2)).erase 1 =
        (Finset.Ico 2 (m + 3)).erase (i    + 2) :=
      Finset.erase_eq_self.2 (by simp)
    rw [h1, e1, show aevalIdentity_2 (0 : VectorModPow p m) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl, bot_sup_eq,
      hs]

omit [Fact p.Prime] in
private theorem aevalIdentityBound {v : VectorModPow p m} {c : ℕ} (h : v c = 0) : aevalIdentity_2 v ≤ hyp 1 c :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (subgroupZModIff.2 h)

omit [Fact p.Prime] in
private theorem disjointAevalIdentity {v : VectorModPow p m} (hvImpl : v 0 = 1) {N : subringInProof_5 p m} (hN : N ≤ hyp 1 0) :
    Disjoint (aevalIdentity_2 v) N := by
  rw [Submodule.disjoint_def]
  intro w hw hw'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hc : c = 0 := by simpa [hvImpl] using subgroupZModIff.1 (hN hw')
  rw [hc, _root_.zero_smul]

omit [Fact p.Prime] in
private theorem aevalIdentityIdentity_39 {v w : VectorModPow p m} {N : subringInProof_5 p m} (hw : w ∈ N) :
    aevalIdentity_2 (v + w) ⊔ N = aevalIdentity_2 v ⊔ N := by
  have key : ∀ {v w : VectorModPow p m}, w ∈ N → aevalIdentity_2 (v + w) ⊔ N ≤ aevalIdentity_2 v ⊔ N := fun {v w} hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self v) hw)) le_sup_right
  have k' := key (v := v + w) (neg_mem hw)
  rw [add_neg_cancel_right] at k'
  exact le_antisymm (key hw) k'

end NameSpanChartKindData

namespace SubfieldActSubgroupZModModulesData
def subgroupRingAut (N : subringInProof_5 p m) (x : toAffinePoint_9 p m ι) : Prop :=
  AtTopCondition p (fun D i => X.pxImpl x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (aevalIdentity_2 (basisVec 0)) ⊞₂ X.ζ N
variable {X} {N : subringInProof_5 p m} {x y : toAffinePoint_9 p m ι}
theorem subgroupRingAut.aevalIff : X.subgroupRingAut N (0 : toAffinePoint_9 p m ι) :=
  AtTopCondition.of_eqImpl fun D i => by rw [X.aevalIdentityIdentity_18]

private theorem subgroupRingAut.shift (h : ModulesCondition N) (hN : N ≤ hyp 1 0) (hx : X.subgroupRingAut N x) (y : toAffinePoint_9 p m ι) :
    AtTopCondition p (fun D i => X.pxImpl (y + x) D i ⊞₂ X.ζ N) fun D i => X.pxImpl y D i ⊞₂ X.ζ N := by
  have L : ∀ z, AtTopCondition p (fun D i => X.mvPolynomialInProof_10 y D i • (X.pxImpl z D i ⊞₂ X.ζ N))
      fun D i => X.pxImpl (y + z) D i ⊞₂ X.ζ N := fun z =>
    (AtTopCondition.of_eqImpl fun D i => by rw [subgroupInProof_17.boxIdentity, X.mvPolynomialIdentity_116 y D i h hN]).trans
      ((X.mvPolynomialGt_5 y z).box (AtTopCondition.reflImpl fun _ _ => X.ζ N))
  unfold subgroupRingAut at hx
  refine (L x).symm.trans ((hx.smul (X.mvPolynomialInProof_10 y)).trans ?_)
  simpa only [add_zero, X.aevalIdentityIdentity_18] using L 0

theorem subgroupRingAut.add (h : ModulesCondition N) (hN : N ≤ hyp 1 0) (hx : X.subgroupRingAut N x) (hy : X.subgroupRingAut N y) :
    X.subgroupRingAut N (x + y) :=
  (subgroupRingAut.shift h hN hy x).trans hx

theorem subgroupRingAut.existsCharZeroIsAlgClosed (h : ModulesCondition N) (hN : N ≤ hyp 1 0) (hx : X.subgroupRingAut N x) : X.subgroupRingAut N (-x) := by
  have S := subgroupRingAut.shift h hN hx (-x)
  rw [neg_add_cancel] at S
  exact S.symm.trans (AtTopCondition.of_eqImpl fun D i => by rw [X.aevalIdentityIdentity_18])

variable (X)

private theorem subringSubfield_2 : X.subgroupRingAut (subringInProof_57 p m) (smImpl (1 : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (basisVec (dNotMemAdjoin m 0))) := by
  have h0 : dNotMemAdjoin m 0 = 2 := by unfold dNotMemAdjoin; split <;> omega
  have e : smImpl (1 : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (basisVec (dNotMemAdjoin m 0) : VectorModPow p m) = Finsupp.single 1 (basisVec 2) := by
    simpa [h0, algEquivRefl] using colIdentityEqFinsupp (p := p) (m := m) (1 : ℤ) (1 : ι → PrimeFieldClosure p) (basisVec 2)
  have mem : (basisVec 2 : VectorModPow p m) ∈ subringInProof_57 p m := by
    rw [subringInProof_57, submoduleSubfieldIdentity_13 (a := 2) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩), submoduleSubfieldEqAevalIdentity (i := 0) (by omega),
      pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have z (v : VectorModPow p m) (hvImpl : v 0 = 1) : X.ζ (aevalIdentity_2 v ⊔ subringInProof_57 p m) = X.ζ (aevalIdentity_2 v) ⊞₂ X.ζ (subringInProof_57 p m) :=
    X.aevalIdentityIdentity_11 (.inl (Submodule.fg_span_singleton _)) (.inl (submoduleFgBiSup _))
      (disjointAevalIdentity hvImpl (finsuppMemSupportedLe (by simp)))
  unfold subgroupRingAut
  rw [e]
  refine ((X.subfieldGtMvPolynomial (basisVec 2)).box (AtTopCondition.reflImpl fun _ _ => X.ζ (subringInProof_57 p m))).trans (AtTopCondition.of_eqImpl fun D i => ?_)
  show X.ζ (aevalIdentity_2 (basisVec 0 + (basisVec 2 : VectorModPow p m).erase 0)) ⊞₂ X.ζ (subringInProof_57 p m) = _
  rw [Finsupp.erase_single_ne (by decide : (0 : ℕ) ≠ 2),
    ← z _ (by simp), aevalIdentityIdentity_39 mem, z _ (by simp)]

section Step
variable {a b : ℕ} (s t : ι → PrimeFieldClosure p)

variable (a b) in
private def castGtDistinct (D : ℕ) (x : ι) : subgroupInProof_17 (Ω.Sub Unit) :=
  (X.gam a (basisVec b) D (t x))⁻¹ * X.gam a (basisVec b) D (s x + t x) * (X.gam a (basisVec b) D (s x))⁻¹

private theorem gamSubmoduleSubfieldEq (D : ℕ) (x : ι) (h : ModulesCondition N) (hN : N ≤ hyp 1 a) :
    X.castGtDistinct a b s t D x • X.ζ N = X.ζ N := by
  have g := fun r => X.gamIdentity_10 a (basisVec b) D r h hN
  rw [castGtDistinct, mul_smul, mul_smul, inv_smul_eq_iff.2 (g (s x)).symm, g,
    inv_smul_eq_iff.2 (g (t x)).symm]

private theorem submoduleSubfieldGt_2 (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) :
    AtTopCondition p (fun D x => X.castGtDistinct a b s t D x • X.pxImpl (smImpl χ (basisVec a)) D x)
      (X.pxImpl (smImpl χ (basisVec a) + -smImpl (χ * matrixInProof_73 s t) (basisVec b))) := by
  have h0 : ∀ u, (0 : toAffinePoint_9 p m ι) u a = 0 := fun _ => rfl
  have h1 := submoduleSubfieldEqZero_2 hab (-(colIdentity s * χ)) h0
  have h2 := submoduleSubfieldEqZero_2 hab (colIdentity (s + t) * χ) h1
  refine (AtTopCondition.of_eqImpl fun D x => ?_).trans
    ((((X.gamGt_4 ha χ h0 hb hab s).smul fun D x => X.gam a (basisVec b) D (s x + t x)).smul
      fun D x => (X.gam a (basisVec b) D (t x))⁻¹).trans
    (((X.gamGt_3 ha χ h1 hb hab (s + t)).smul fun D x => (X.gam a (basisVec b) D (t x))⁻¹).trans
      ((X.gamGt_4 ha χ h2 hb hab t).trans (AtTopCondition.of_eqImpl fun D x => congrArg (X.pxImpl · D x)
        (by rw [add_zero, ← addIdentity_37, ← addIdentity_37, ← submoduleSubfieldSubfieldEq, matrixInProof_73]; congr 2; ring)))))
  rw [castGtDistinct, mul_smul, mul_smul, add_zero]

private theorem matrixSubmoduleSubfield_2 (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : ModulesCondition N)
    (hN : N ≤ hyp 1 0)
    (rel : AtTopCondition p (fun D x => X.castGtDistinct a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)}
    (hχ : X.subgroupRingAut N (smImpl χ (basisVec a))) : X.subgroupRingAut N (smImpl (χ * matrixInProof_73 s t) (basisVec b)) := by
  have H : X.subgroupRingAut N (smImpl χ (basisVec a) + -smImpl (χ * matrixInProof_73 s t) (basisVec b)) := by
    have hz : (aevalIdentity_2 (basisVec 0) : subringInProof_5 p m) ≤ hyp 1 a :=
      aevalIdentityBound (Finsupp.single_eq_of_ne ha)
    unfold subgroupRingAut at hχ ⊢
    refine ((X.submoduleSubfieldGt_2 s t ha hb hab χ).box rel).symm.trans ?_
    refine (AtTopCondition.of_eqImpl fun D x => (subgroupInProof_17.boxIdentity _ _ _).symm).trans
      ((hχ.smul (X.castGtDistinct a b s t)).trans ?_)
    refine (AtTopCondition.of_eqImpl fun D x => ?_).trans ((AtTopCondition.reflImpl fun _ _ => X.ζ (aevalIdentity_2 (basisVec 0))).box rel)
    rw [subgroupInProof_17.boxIdentity, X.gamSubmoduleSubfieldEq s t D x (.inl (Submodule.fg_span_singleton _)) hz]
  simpa using (subgroupRingAut.existsCharZeroIsAlgClosed h hN H).add h hN hχ

private theorem subringGt_17 {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    AtTopCondition p (fun D x => X.castGtDistinct (dNotMemAdjoin m i) (dNotMemAdjoin m (i + 1)) s t D x • X.ζ (subringInProof_57 p m))
      fun _ _ => X.ζ (subringInProof_57 p m) := by
  have hab : dNotMemAdjoin m i ≠ dNotMemAdjoin m (i + 1) := by unfold dNotMemAdjoin; split <;> split <;> omega
  have canonicalHeights_15 : ModulesCondition (primrecGtUnpair_2 i (dNotMemAdjoin m i) (dNotMemAdjoin m (i + 1)) 0 : subringInProof_5 p m) :=
    .inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
  rw [subringEqIco hi, X.aevalIdentityIdentity_11 canonicalHeights_15 (.inl (submoduleFgBiSup _))
    ((Finsupp.disjoint_supported_supported (by simp)).mono (subringLeFinsupp _ _ _)
      (finsuppBound_19 _))]
  exact (AtTopCondition.of_eqImpl fun D x => subgroupInProof_17.boxIdentity _ _ _).trans ((X.gamGt_2 hi hab s t hst).box
    (AtTopCondition.of_eqImpl fun D x => X.gamSubmoduleSubfieldEq s t D x (.inl (submoduleFgBiSup _)) (finsuppMemSupportedLe (by simp))))

end Step

private theorem subringMemRange (s t : ℕ → ι → PrimeFieldClosure p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ}
    (hi : i ≤ m + 1) :
    X.subgroupRingAut (subringInProof_57 p m) (smImpl (∏ j ∈ Finset.range i, matrixInProof_73 (s j) (t j)) (basisVec (dNotMemAdjoin m i))) := by
  induction i with
  | zero => rw [Finset.prod_range_zero]; exact X.subringSubfield_2
  | succ i ih =>
    rw [Finset.prod_range_succ]
    exact X.matrixSubmoduleSubfield_2 (s i) (t i) (by unfold dNotMemAdjoin; split <;> omega) (by unfold dNotMemAdjoin; split <;> omega)
      (by unfold dNotMemAdjoin; split <;> split <;> omega) (.inl (submoduleFgBiSup _)) (finsuppMemSupportedLe (by simp))
      (X.subringGt_17 (s i) (t i) (by omega) (h i)) (ih (by omega))

private theorem submoduleSubfield_39 {χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)} (h : X.subgroupRingAut (subringInProof_57 p m) (smImpl χ (basisVec 1))) :
    X.subgroupRingAut ⊥ (smImpl χ (basisVec 1)) := by
  obtain ⟨c, hc⟩ := h
  refine AtTopCondition.box ⟨c, hc.mono fun D hD i => X.inductionOnEmpty 1 (Finset.Ico 2 (m + 3))
    (j := fun l => m + 3 - l) (fun l hl => by simp at hl; omega)
    (fun l hl => ?_) (fun l hl => ?_) (hD i)⟩
    (AtTopCondition.reflImpl _)
  all_goals
    have hl2Impl : 2 ≤ l := (Finset.mem_Ico.1 hl).1
    have hAlgebraMapNeZero : l ≠ 0 := by omega
  · refine X.overInProof_11 (W := hyp 1 l) (fun u hu => .inl ⟨Submodule.fg_span_singleton _,
      aevalIdentityBound ?_⟩)
      (.inr ⟨filterUpwardsEventuallyNeAtTop 1 0, subgroupZModIff.2 (Finsupp.single_eq_of_ne hAlgebraMapNeZero.symm)⟩)
      (fun t => by
        rw [coeffIdentity_20]
        exact zsmul_mem (subgroupZModIff.2 (Finsupp.single_eq_of_ne (show l ≠ 1 by omega))) _)
      D i
    simpa [Finsupp.erase_ne hAlgebraMapNeZero, Finsupp.single_eq_of_ne hAlgebraMapNeZero] using subgroupZModIff.1 hu
  · exact Over.zeta (X := X) (.inl ⟨Submodule.fg_span_singleton _,
      aevalIdentityBound (Finsupp.single_eq_of_ne hAlgebraMapNeZero)⟩)

theorem matrixSubmoduleSubfield (s t : Fin (m + 1) → ι → PrimeFieldClosure p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.subgroupRingAut ⊥ (smImpl (∏ j, matrixInProof_73 (s j) (t j)) (basisVec 1)) := by
  have e :=
    X.subringMemRange (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ _ => h _ _) le_rfl
  rw [show dNotMemAdjoin m (m + 1) = 1 by unfold dNotMemAdjoin; split <;> omega, Finset.prod_range] at e
  simpa only [Fin.ofNat_val_eq_self] using X.submoduleSubfield_39 e

theorem submoduleSubfield_15 {χ χ' : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)} (h : χ - χ' ∈ colLeSpan (ι → PrimeFieldClosure p) ^ (m + 1)) :
    AtTopCondition p (X.pxImpl (smImpl χ (basisVec 1))) (X.pxImpl (smImpl χ' (basisVec 1))) := by
  have A : ModulesCondition (⊥ : subringInProof_5 p m) := .inl Submodule.fg_bot
  have B : (⊥ : subringInProof_5 p m) ≤ hyp 1 0 := bot_le
  have F : X.subgroupRingAut ⊥ (smImpl (χ - χ') (basisVec 1)) := by
    have hc := addEqMatrix_3 m h
    generalize χ - χ' = z at hc ⊢
    induction hc using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨s, t, hst, rfl⟩ := hx; exact X.matrixSubmoduleSubfield s t hst
    | zero => rw [subringMvPowerSeries_3]; exact subgroupRingAut.aevalIff
    | add x y _ _ hx hy => rw [addIdentity_37]; exact hx.add A B hy
    | neg x _ hx => rw [submoduleSubfieldSubfieldEq]; exact hx.existsCharZeroIsAlgClosed A B
  have S := subgroupRingAut.shift A B F (smImpl χ' (basisVec 1))
  rw [← addIdentity_37, add_sub_cancel] at S
  simpa only [X.bGt.bot, boxEqTop] using S
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules
