module

public import P.CellFunctionalCalculus.CellStabilisers.CellStab
public import P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
import P.CellFunctionalCalculus.CellStabilisers.Periodic

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry GenerateFromOneDivMulCancelTheory
variable {K : Type} [Field K] {M M' : FiniteMassSubmoduleSystem.{0} K} {X : Type} [MeasurableSpace X]

def PderivGtCondition {β : Type} (p D : ℕ) (f : ℝ → β) : Prop := ∀ a, f (a + 1 / (p : ℝ) ^ D) = f a

def MatrixZModCondition.TorCondition (N : MatrixZModCondition M) (p D : ℕ) (c : ℝ) (y : M.F) : Prop :=
  ∀ f : ℝ → K, MeasurableSetRangeCountableCellData f → PderivGtCondition p D f → LocSubmoduleCondition_2 (N.instMulIdentityCard f) y y (c / (p : ℝ) ^ D)

namespace MatrixZModCondition.TorCondition
variable {N N' : MatrixZModCondition M} {p D : ℕ} {c c' : ℝ} {y y' : M.F}
theorem zeroDivStab (h : N.DifferentiableOnIccCondition y) : N.TorCondition p D 0 y := fun f _ _ =>
    by simpa using LocSubmoduleCondition_2.subZeroSubmoduleSystem fun a => MatrixZModCondition.stabInProof (n := N) (h a) f
theorem mono (h : N.TorCondition p D c y) (hc : c ≤ c') : N.TorCondition p D c' y := fun f hf hp => (h f hf hp).mono
    (div_le_div_of_nonneg_right hc (by positivity))
theorem existsCharZeroIsAlgClosed (h : N.TorCondition p D c y) : N.existsCharZeroIsAlgClosed.TorCondition p D c y := fun f hf hp => by
  rw [MatrixZModCondition.measurableNegFramePreGt]
  exact h _ (hf.comp measurable_neg) fun a => by simpa using (hp (-(a + 1 / (p : ℝ) ^ D))).symm
theorem box (h : N.TorCondition p D c y) (h' : N.TorCondition p D c' y') : N.TorCondition p D (c + c') (y ⊞₂ y') :=
  fun f hf hp => add_div c c' _ ▸ (h f hf hp).box (h' f hf hp)
theorem isOpenMemTarget (h : N.TorCondition p D c y) (h' : CondSuccCondition y y' (c' / (p : ℝ) ^ D)) : N.TorCondition p D (c + 2 * c') y' :=
  fun f hf hp => by
  convert ((h f hf hp).subSubSubgroupSub h').addCommSubSub h'.symm using 1
  ring
theorem mvPolynomialIdentity (h : N.TorCondition p D c y) {u : (mvPolynomialMatrix M)ˣ} (hu : N.CommuteIsHomogeneousCondition u.1) : N.TorCondition p D c (subgroupSub u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem isHomogeneousIff_2 {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) : (N.map h).TorCondition p D c (isHomogeneousInProof h y) ↔
    N.TorCondition p D c y := by simp only [MatrixZModCondition.TorCondition, ← MatrixZModCondition.measurableIdCellIdentityEq, isHomogeneousIff_3]
theorem equivEqZero (hy : N'.DifferentiableOnIccCondition y) (h₁ : N'.DifferentiableOnIccCondition N.up) (h₂ : N'.DifferentiableOnIccCondition N.totalDegreeIffEval) 
    (h : N.TorCondition p D c (y ⊞₂ N'.up)) : N.TorCondition p D c y := fun f hf hp =>
  (h f hf hp).equivEqZero N'.topInProof hy hy (MatrixZModCondition.stabIff.1 (MatrixZModCondition.topStabIff (n := N') (m := N) h₁ h₂ f)).2
end MatrixZModCondition.TorCondition

section Cell
variable {C : MeasurableSpaceMeasureFinCellData X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : SubMeasurableMemCellData C h₁) (H₂ : SubMeasurableMemCellData C h₂) {p D : ℕ}
    {c c' : ℝ} {y : M.F}
include H₁ H₂ in
theorem SubMeasurableMemCellData.add : SubMeasurableMemCellData C (h₁ + h₂) := ⟨H₁.measurableGtENNReal.add H₂.measurableGtENNReal, H₁.mem.add H₂.mem⟩
include H₁ in
theorem SubMeasurableMemCellData.mul (a : ℝ) : SubMeasurableMemCellData C fun x => a * h₁ x := ⟨H₁.measurableGtENNReal.const_mul a, H₁.mem.const_mul a⟩
theorem powGt_18 (F₁ : (subMembershipMem H₁).TorCondition p D c y) (F₂ : (subMembershipMem H₂).TorCondition p D c' y) 
    {φ : ℝ × ℝ → K} (hφ : MeasurableSetRangeCountableCellData φ) (p₁ : ∀ b, PderivGtCondition p D fun a => φ (a, b))
    (p₂ : ∀ a, PderivGtCondition p D fun b => φ (a, b)) :
    LocSubmoduleCondition_2 (addIdentity_57 C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  have one : MeasurableSetRangeCountableCellData (1 : ℝ → K) ∧ PderivGtCondition p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have submoduleInProof_2 : ∀ T : Set ℝ, MeasurableSet T → MeasurableSetRangeCountableCellData (T.indicator (1 : ℝ → K) ∘ polynomialIdentity p D) ∧ PderivGtCondition p D
      (T.indicator (1 : ℝ → K) ∘ polynomialIdentity p D) :=
    fun T hT => ⟨(MeasurableSetRangeCountableCellData.indicatorInProof hT).comp (measurablePolynomialIdentity p D), (periodicPolynomialIdentity p D).comp _⟩
  rw [show (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (polynomialIdentity p D (h₁ x), polynomialIdentity p D (h₂ x)) from
    funext fun x => (polynomialIdentityIdentity_16 (f := fun b => φ (h₁ x, b)) (p₂ _) _).symm.trans
      (polynomialIdentityIdentity_16 (f := fun a => φ (a, polynomialIdentity p D (h₂ x))) (p₁ _) _).symm]
  refine submoduleSpanInProof_10
    (S := {F | ∃ f g : ℝ → K, MeasurableSetRangeCountableCellData f ∧ PderivGtCondition p D f ∧ MeasurableSetRangeCountableCellData g ∧ PderivGtCondition p D g ∧ F = f ∘ h₁ * g ∘ h₂})
    ⟨1, 1, one.1, one.2, one.1, one.2, funext fun _ => by simp⟩ ?_ ?_ ?_
    (Measurable.prodMk (measurableGenerateFrom fun T hT =>
        ⟨T.indicator 1 ∘ polynomialIdentity p D, 1, (submoduleInProof_2 T hT).1, (submoduleInProof_2 T hT).2, one.1, one.2, funext fun x =>
          (Set.indicator_comp_right (g := 1) fun x => polynomialIdentity p D (h₁ x)).trans (mul_one _).symm⟩)
      (measurableGenerateFrom fun T hT =>
        ⟨1, T.indicator 1 ∘ polynomialIdentity p D, one.1, one.2, (submoduleInProof_2 T hT).1, (submoduleInProof_2 T hT).2, funext fun x =>
          (Set.indicator_comp_right (g := 1) fun x => polynomialIdentity p D (h₂ x)).trans (one_mul _).symm⟩)) hφ
  · rintro _ ⟨f, g, hf, pf, hg, subringInProof_22, rfl⟩ _ ⟨f', g', hf', pf', hg', pfInProof, rfl⟩
    exact ⟨f * f', g * g', hf.map₂ hf' (· * ·), fun a => congr_arg₂ (· * ·) (pf a) (pf' a),
      hg.map₂ hg' (· * ·), fun a => congr_arg₂ (· * ·) (subringInProof_22 a) (pfInProof a),
      funext fun _ => mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, -, hg, -, rfl⟩
    exact (hf.comp H₁.measurableGtENNReal).map₂ (hg.comp H₂.measurableGtENNReal) (· * ·)
  · rintro _ ⟨f, g, hf, pf, hg, subringInProof_22, rfl⟩
    rw [addIdentityIdentity (hf.comp H₁.measurableGtENNReal) (hg.comp H₂.measurableGtENNReal), ← comapSubmoduleCellEq H₁ hf, ← comapSubmoduleCellEq H₂ hg, add_div]
    exact (F₁ f hf pf).mul (F₂ g hg subringInProof_22)
theorem measurableFstMeasurableSnd (F₁ : (subMembershipMem H₁).TorCondition p D c y) (F₂ : (subMembershipMem H₂).TorCondition p D c' y) :
    (subMembershipMem (H₁.add H₂)).TorCondition p D (c + c') y := fun f hf hp => by
  rw [comapSubmoduleCellEq _ hf]
  exact powGt_18 H₁ H₂ F₁ F₂ (φ := fun q => f (q.1 + q.2))
    (hf.comp (measurable_fst.add measurable_snd))
    (fun b a => by simpa only [add_right_comm] using hp (a + b))
    fun a b => by simpa only [← add_assoc] using hp (a + b)
theorem torInProof (hp : p ≠ 0) (F₁ : (subMembershipMem H₁).TorCondition p D c y) (F₂ : (subMembershipMem H₂).TorCondition p D c' y)
    (t : Kˣ) :
    CondSuccCondition (subgroupSub ((subMembershipMem (H₁.add H₂)).tor p D t) • y)
      (subgroupSub ((subMembershipMem H₁).tor p D t * (subMembershipMem H₂).tor p D t) • y) ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  let e : ℝ × ℝ → ℤ := fun q => coeffFinsuppMeasurableId p D (q.1 + q.2) - coeffFinsuppMeasurableId p D q.1 - coeffFinsuppMeasurableId p D q.2
  have starIdentity_2 : MeasurableSetRangeCountableCellData e := (((coeffFinsuppMeasurable p D).comp (measurable_fst.add measurable_snd)).map₂
    ((coeffFinsuppMeasurable p D).comp measurable_fst) (· - ·)).map₂
    ((coeffFinsuppMeasurable p D).comp measurable_snd) (· - ·)
  have bi : ∀ g : ℤ → K, LocSubmoduleCondition_2 (addIdentity_57 C fun x => g (e (h₁ x, h₂ x))) y y ((c + c') / (p : ℝ) ^ D) :=
    fun g => powGt_18 H₁ H₂ F₁ F₂ (φ := fun q => g (e q)) (starIdentity_2.map g)
      (fun b a => congrArg g (by
        simp only [e]; rw [add_right_comm, powEqAdd_4 hq, powEqAdd_4 hq]; ring))
      fun a b => congrArg g (by
        simp only [e]; rw [← add_assoc, powEqAdd_4 hq, powEqAdd_4 hq]; ring)
  let f : X → Kˣ := fun x => t ^ e (h₁ x, h₂ x)
  have hf : MeasurableSetRangeCountableCellData f := (starIdentity_2.comp (H₁.measurableGtENNReal.prodMk H₂.measurableGtENNReal)).map (t ^ ·)
  have s : MeasurableSetRangeCountableCellData fun a => (t : K) ^ coeffFinsuppMeasurableId p D a := (coeffFinsuppMeasurable p D).map _
  set T := (subMembershipMem H₁).tor p D t * (subMembershipMem H₂).tor p D t
  set T₀ := (subMembershipMem (H₁.add H₂)).tor p D t
  have s2 : MeasurableSetRangeCountableCellData ((fun a => (t : K) ^ coeffFinsuppMeasurableId p D a) ∘ h₁ * (fun a => (t : K) ^ coeffFinsuppMeasurableId p D a) ∘ h₂) :=
    (s.comp H₁.measurableGtENNReal).map₂ (s.comp H₂.measurableGtENNReal) (· * ·)
  have key : T₀.1 = T.1 * addIdentity_57 C fun x => (f x : K) := by
    simp only [T, T₀, Units.val_mul, MatrixZModCondition.torEqPow, comapSubmoduleCellEq _ s]
    rw [← addIdentityIdentity (s.comp H₁.measurableGtENNReal) (s.comp H₂.measurableGtENNReal),
      ← addIdentityIdentity s2 (hf.map Units.val)]
    congr 1
    funext x
    simp only [Function.comp, Pi.mul_apply, Pi.add_apply, f, e, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  set u : (mvPolynomialMatrix M)ˣ := T⁻¹ * T₀
  have hu : u.1 = addIdentity_57 C fun x => (f x : K) := by rw [Units.val_mul, key, Units.inv_mul_cancel_left]
  rw [show T₀ = T * u from (mul_inv_cancel_left T T₀).symm, map_mul, mul_smul]
  refine (subgroupSubIff.2 ⟨?_, ?_⟩).smul (subgroupSub T)
  · exact hu ▸ bi fun n => ((t ^ n : Kˣ) : K)
  · exact unitsInvEqOfMulEqOneRightGt hf hu ▸ bi fun n => (((t ^ n)⁻¹ : Kˣ) : K)
theorem powNeZeroMeasurableId (hp : p ≠ 0) (e : ℕ) (F : (subMembershipMem (H₁.mul ((p : ℝ) ^ e))).TorCondition p D c y) :
    (subMembershipMem H₁).TorCondition p (D + e) (c * (p : ℝ) ^ e) y := fun f hf hper => by
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  have hs : MeasurableSetRangeCountableCellData fun a => f (a / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have g := F _ hs fun a => by
    show f ((a + _) / _) = _
    rw [add_div, div_div, ← pow_add]
    exact hper _
  rw [comapSubmoduleCellEq _ hs] at g
  rw [comapSubmoduleCellEq _ hf, pow_add, mul_div_mul_right _ _ hq]
  convert g using 2
  funext x
  simp [hq]
end Cell

theorem outPrime_12 (p : ℕ) [Fact p.Prime] [CharP K p] {N : MatrixZModCondition M} {y : M.F}
    (h : ∀ j i : ℕ, LocSubmoduleCondition_2 (N.instMulIdentityCard fun a => stabInProof_2 K (-1) (-1) i (coeffFinsuppMeasurableId p j a)) y y (i / (p : ℝ) ^ j))
    (D : ℕ) : N.TorCondition p D 1 y := fun f hf hper => by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  rw [show f = f ∘ polynomialIdentity p D from funext fun a => (polynomialIdentityIdentity_16 hper a).symm]
  refine submoduleSpanInProof_10 (S := periodicInProof_2 K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (periodicMembership hp.ne_zero D)
    ?_ ?_ (measurableGenerateFrom_2 hp.one_lt D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact (coeffFinsuppMeasurable _ _).map g
  rintro _ ⟨k, g, hg, rfl⟩
  obtain ⟨co, hcoImpl⟩ := rangeIdentity_71 p k hg
  refine (submoduleSpanInduction_5
    (S := {F | ∃ i < p ^ k, F = fun a => stabInProof_2 K (-1) (-1) i (coeffFinsuppMeasurableId p (D + k) a)})
    (by rintro _ ⟨i, -, rfl⟩; exact (coeffFinsuppMeasurable _ _).map _) (by
      rintro _ ⟨i, hi, rfl⟩
      exact (h (D + k) i).mono ((div_le_div_of_nonneg_right
        (by exact_mod_cast hi.le : (i : ℝ) ≤ (p : ℝ) ^ k) (by positivity)).trans_eq
        (by rw [pow_add]; field_simp))) ?_).2
  rw [show g ∘ coeffFinsuppMeasurableId p (D + k) = ∑ i ∈ Finset.range (p ^ k),
    co i • fun a => stabInProof_2 K (-1) (-1) i (coeffFinsuppMeasurableId p (D + k) a) from funext fun a => by simp [hcoImpl]]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def AtTopOfForallCondition (N : MatrixZModCondition M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.F) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.TorCondition p D c (y D i)
namespace AtTopOfForallCondition
variable {N N' : MatrixZModCondition M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.F}
theorem zeroDivStab (h : ∀ D i, N.DifferentiableOnIccCondition (y D i)) : AtTopOfForallCondition N p y := ⟨0, .of_forall fun D i =>
    MatrixZModCondition.TorCondition.zeroDivStab (h D i)⟩
theorem existsCharZeroIsAlgClosed (h : AtTopOfForallCondition N p y) : AtTopOfForallCondition N.existsCharZeroIsAlgClosed p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).existsCharZeroIsAlgClosed
theorem box (h : AtTopOfForallCondition N p y) (h' : AtTopOfForallCondition N p y') : AtTopOfForallCondition N p fun D i => y D i ⊞₂ y' D i :=
  h.elim fun c hc => h'.elim fun c' hc' =>
  ⟨c + c', (hc.and hc').mono fun D hD i => (hD.1 i).box (hD.2 i)⟩
theorem hcAnd (h : AtTopOfForallCondition N p y) (h' : AtTopCondition p y y') : AtTopOfForallCondition N p y' :=
  h.elim fun c hc => h'.elim fun c' hc' =>
  ⟨c + 2 * c', (hc.and hc').mono fun D hD i => (hD.1 i).isOpenMemTarget (hD.2 i)⟩
theorem mvPolynomialIdentity (h : AtTopOfForallCondition N p y) {u : ℕ → ι → (mvPolynomialMatrix M)ˣ} (hu : ∀ D i, N.CommuteIsHomogeneousCondition (u D i).1) :
    AtTopOfForallCondition N p fun D i => subgroupSub (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).mvPolynomialIdentity (hu D i)
theorem comp (h : AtTopOfForallCondition N p y) (f : ℕ → ι' → ι) : AtTopOfForallCondition N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem finiteRangeBddAbove {J : Type} [Finite J] (f : ι → J) 
    (h : ∀ j, AtTopOfForallCondition N p fun D (i : {i // f i = j}) => y D i) : AtTopOfForallCondition N p y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩)
    |>.mono (hC (Set.mem_range_self _))⟩
end AtTopOfForallCondition

end ArithmeticProofFramework.PrimePowerModules
