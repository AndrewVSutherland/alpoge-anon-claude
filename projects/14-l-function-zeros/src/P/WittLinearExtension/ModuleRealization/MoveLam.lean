module

public import P.WittLinearExtension.ModuleRealization.LamZModCondition
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanUnivGtAdd
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.Reindex
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe
public import P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2
public import P.CellFunctionalCalculus.CellStabilisers.CellStab

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace LamSubmoduleCondition_4

section Lattice
variable {L : Type} [CompleteRankLattice L]

theorem lineEqInProof (e : subgroupInProof_17 L) (t : ℝ≥0) (x : L2Filtration L) : e • (t • x) = t • (e • x) :=
  L2Filtration.lipschitzWithMkOneEq _ _ _ t x

theorem valueEqZero_396 (e : subgroupInProof_17 L) : e • (0 : L2Filtration L) = 0 :=
  L2Filtration.valueEqZero_47 _ _ _

theorem spanIdentity_96 (e : subgroupInProof_17 L) {σ : Type} (s : Finset σ) (x : σ → L2Filtration L) :
    e • ResidueGeometry.boxSum s x = ResidueGeometry.boxSum s fun α => e • x α := by
  simp only [ResidueGeometry.boxSum]
  induction s.toList with
  | nil => exact valueEqZero_396 e
  | cons b l ih => simp only [List.map_cons, List.foldr_cons]; rw [subgroupInProof_17.boxIdentity, ih]

theorem eqOrNeNNReal {x y : L2Filtration L} {c : ℝ} (h : CondSuccCondition x y c) (t : ℝ≥0) : CondSuccCondition (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [L2Filtration.arithmeticActionLeftMulMatrix, L2Filtration.arithmeticActionLeftMulMatrix, L2Filtration.evalIffEqConst, L2Filtration.evalIffEqConst, NNReal.coe_zero, zero_mul]
    exact CondSuccCondition.reflImpl _ le_rfl
  · have key : ∀ a : ℝ, (a - t * c) / t = a / t - c := fun a => by
      have : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht
      field_simp
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [L2Filtration.stepBoundInProof ht, L2Filtration.stepBoundInProof ht, key]
      exact h.1 _
    · rw [L2Filtration.stepBoundInProof ht, L2Filtration.stepBoundInProof ht, key]
      exact h.2 _

theorem spanUniv_16 {σ : Type} (s : Finset σ) {x y : σ → L2Filtration L} {c : ℝ} (h : ∀ α, CondSuccCondition (x α) (y α) c) :
    CondSuccCondition (ResidueGeometry.boxSum s x) (ResidueGeometry.boxSum s y) (s.card * c) := by
  have lists : ∀ l : List σ, CondSuccCondition ((l.map x).foldr (· ⊞₂ ·) 0) ((l.map y).foldr (· ⊞₂ ·) 0) (l.length * c) := by
    intro l
    induction l with
    | nil => simpa using CondSuccCondition.reflImpl (0 : L2Filtration L) le_rfl
    | cons b l ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
      exact ((h b).box ih).mono (le_of_eq (by ring))
  simpa [ResidueGeometry.boxSum, Finset.length_toList] using lists s.toList
end Lattice

section NameSpanChartKindData
variable {p : ℕ} [Fact p.Prime] {A : Type} [Fintype A]

theorem sumIdentity_66 (r : A → WittVectorSubfieldCarrier p) (n : ℕ) : finsuppSingle_7 r n = ∑ k, if matrixInProof_57 A k = n then r k else 0 := by
  unfold finsuppSingle_7
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]

theorem finsuppFinsetSumApplyEq (r : A → WittVectorSubfieldCarrier p) (k : A) : finsuppSingle_7 r (matrixInProof_57 A k) = r k := by
  rw [sumIdentity_66, Finset.sum_eq_single k (fun k' _ hk' => by simp [(matrixInProof_57 A).injective.ne hk'])
    (fun hk => absurd (Finset.mem_univ k) hk)]
  simp

theorem valueEqZero_178 (r : A → WittVectorSubfieldCarrier p) {n : ℕ} (hn : ∀ k, matrixInProof_57 A k ≠ n) : finsuppSingle_7 r n = 0 := by
  rw [sumIdentity_66]
  simp [hn]

theorem matrixNeZero_5 (k : A) : matrixInProof_57 A k ≠ 0 := by
  simp [matrixInProof_57]

theorem updateIdentity_13 [DecidableEq A] {σ : Type} (l : A) (t : (PrimeFieldClosure p)ˣ) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α : σ) :
    finsuppSingle_7 (matrixInProof_90 l t w α) = (finsuppSingle_7 (w α)).update (matrixInProof_57 A l)
      (WittVector.teichmuller p (t : PrimeFieldClosure p) * finsuppSingle_7 (w α) (matrixInProof_57 A l)) := by
  ext n
  rw [Finsupp.update_apply]
  by_cases hn : ∃ k, matrixInProof_57 A k = n
  · obtain ⟨k, rfl⟩ := hn
    simp only [finsuppFinsetSumApplyEq, (matrixInProof_57 A).injective.eq_iff]
    by_cases hk : k = l
    · subst hk
      simp [matrixInProof_90]
    · simp [matrixInProof_90, hk]
  · push Not at hn
    rw [valueEqZero_178 _ hn, valueEqZero_178 _ hn, ite_eq_right_iff.2 fun e => absurd e.symm (hn l)]

theorem coeffLinearIndependent {σ : Type} {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w) (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODConditionCondition := by
  have ne : (fun l => (w α l).coeff 0) ≠ 0 := LinearIndependent.ne_zero α hw
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  exact ⟨matrixInProof_57 A l, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

omit [Fintype A] in
theorem subfieldToFun [NeZero p] {σ : Type} [DecidableEq A] (l : A) (t : (PrimeFieldClosure p)ˣ) {w : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hw : OrthonormalCondition w) : OrthonormalCondition (matrixInProof_90 l t w) := by
  let f : (A → PrimeFieldClosure p) →ₗ[PrimeFieldClosure p] (A → PrimeFieldClosure p) :=
    { toFun := fun v k => if k = l then (t : PrimeFieldClosure p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have algebraMapIdentity_6 := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using algebraMapIdentity_6
    · simpa [f, hk] using algebraMapIdentity_6
  have mvPolynomialIffEval : (fun α k => (matrixInProof_90 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, matrixInProof_90, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, matrixInProof_90, hk]
  unfold OrthonormalCondition
  rw [mvPolynomialIffEval]
  exact hw.map' f ker
end NameSpanChartKindData

end LamSubmoduleCondition_4

open LamSubmoduleCondition_4 in
theorem moveLam : LamSubmoduleCondition_4 := by
  intro dataInProof_12 move p _ _ W _ D S U lam m hU hI ok R A _ _ Z h g l hZImpl hg0 hgh hCenterEqTop σ _ w a t hw
  set H := actInProof_4 m Z with hPInProof_3
  have hH := dataInProof_12 p m Z hZImpl
  let B : Matrix σ A (WittVectorSubfieldCarrier p) → R.Ω.F := fun u => ResidueGeometry.boxSum Finset.univ fun α =>
    ResidueGeometry.boxSum Finset.univ fun j : Fin (m + 1) => a (α, j) • R.Λ.line (finsuppSingle_7 (u α)) ((j : ℕ) + 1)
  have hj : ∀ j : Fin (m + 1), (j : ℕ) + 1 ≤ m + 1 := fun j => by omega
  have hv0Impl : ∀ r : A → WittVectorSubfieldCarrier p, finsuppSingle_7 r 0 = 0 := fun r => valueEqZero_178 r fun k => matrixNeZero_5 k
  have term : ∀ u : Matrix σ A (WittVectorSubfieldCarrier p), OrthonormalCondition u → ∀ α (j : Fin (m + 1)),
      H • isHomogeneousInProof R.hφ (R.Λ.line (finsuppSingle_7 (u α)) ((j : ℕ) + 1)) =
        h • isHomogeneousInProof R.hφ (R.X.a g • R.Λ.line (finsuppSingle_7 (u α)) ((j : ℕ) + 1)) := by
    intro u hu α j
    rw [R.Λ.hSubmoduleSubfieldIdentity g _ _ (hv0Impl _) (coeffLinearIndependent hu α) (hj j) hg0 hgh]
    refine move p W D S U lam m hU hI ok R h H g _ _ (hv0Impl _) (coeffLinearIndependent hu α) (hj j) hg0 hgh ?_
    intro n hn
    by_cases hk : ∃ k, matrixInProof_57 A k = n
    · obtain ⟨k, rfl⟩ := hk
      rw [hH k, hCenterEqTop k]
    · push Not at hk
      exact absurd (valueEqZero_178 _ hk) hn
  have expand : ∀ u : Matrix σ A (WittVectorSubfieldCarrier p), OrthonormalCondition u →
      actSpan R Z u a = isHomogeneousInProof (R.hφ.comp (W.rank_act h)) (R.X.a g • B u) := by
    intro u hu
    show H • _ = h • isHomogeneousInProof R.hφ (R.X.a g • B u)
    simp only [B, spanIdentity_96, lineEqInProof]
    show isHomogeneousInProof (W.rank_act H) _ = isHomogeneousInProof (W.rank_act h) (isHomogeneousInProof R.hφ _)
    simp only [ResidueGeometry.spanIdentity_16, FiniteMassSubmoduleSystem.coneIdentity_2]
    refine congrArg _ (funext fun α => congrArg _ (funext fun j => congrArg _ ?_))
    exact term u hu α j
  have pull : ∀ (TrdegOverCondition : ℕ) (s : (PrimeFieldClosure p)ˣ) (Y : R.Ω.F),
      subgroupSub ((factorialMatrixMatrix R h g (matrixInProof_57 A l)).tor p TrdegOverCondition s) • isHomogeneousInProof (R.hφ.comp (W.rank_act h)) (R.X.a g • Y) =
        isHomogeneousInProof (R.hφ.comp (W.rank_act h)) (R.X.a g • (subgroupSub ((R.X.nlImpl (matrixInProof_57 A l)).tor p TrdegOverCondition s) • Y)) := by
    intro TrdegOverCondition s Y
    have maxIdentity : factorialMatrixMatrix R h g (matrixInProof_57 A l) =
        MatrixZModCondition.map (R.hφ.comp (W.rank_act h)) (R.X.subfieldInProof_8 g (R.X.nlImpl (matrixInProof_57 A l))) := rfl
    rw [maxIdentity, ← MatrixZModCondition.unitsEqTor _ (R.hφ.comp (W.rank_act h)), ← isHomogeneousEqSubgroupSub, smul_smul, ← R.X.torEqSubfield, mul_smul]
  have line : ∀ i : σ × Fin (m + 1), AtTopCondition_2 p
      (fun TrdegOverCondition => subgroupSub ((R.X.nlImpl (matrixInProof_57 A l)).tor p TrdegOverCondition (adjoinRoot TrdegOverCondition t)) •
        R.Λ.line (finsuppSingle_7 (w i.1)) ((i.2 : ℕ) + 1))
      (R.Λ.line (finsuppSingle_7 (matrixInProof_90 l t w i.1)) ((i.2 : ℕ) + 1)) := by
    intro i
    rw [updateIdentity_13]
    exact R.Λ.hJLeAdd _ t _ _ (matrixNeZero_5 l) (hv0Impl _) (coeffLinearIndependent hw i.1) (hj i.2)
  choose c hc using line
  set C : ℝ := ∑ i, |c i| with hC
  set matrixInProof_19 : ℝ := ∑ i, (a i : ℝ) with isCoprimeAlgebraMap_2
  have hC0Impl : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hci : ∀ i, c i ≤ C := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  have hai : ∀ i, (a i : ℝ) ≤ matrixInProof_19 := fun i =>
    Finset.single_le_sum (f := fun i => (a i : ℝ)) (fun i _ => (a i).2) (Finset.mem_univ i)
  refine ⟨(Finset.univ : Finset σ).card * ((Finset.univ : Finset (Fin (m + 1))).card * (matrixInProof_19 * C)), ?_⟩
  filter_upwards [eventually_all.2 hc] with TrdegOverCondition hD
  have hpD : (0 : ℝ) < (p : ℝ) ^ TrdegOverCondition := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have hCD : 0 ≤ C / (p : ℝ) ^ TrdegOverCondition := div_nonneg hC0Impl hpD.le
  rw [expand w hw, expand _ (subfieldToFun l t hw), pull]
  refine (isHomogeneousIff _).2 (CondSuccCondition.smul _ ?_)
  simp only [B, spanIdentity_96, lineEqInProof]
  have inner : ∀ α, CondSuccCondition
      (ResidueGeometry.boxSum Finset.univ fun j : Fin (m + 1) => a (α, j) •
        (subgroupSub ((R.X.nlImpl (matrixInProof_57 A l)).tor p TrdegOverCondition (adjoinRoot TrdegOverCondition t)) • R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1)))
      (ResidueGeometry.boxSum Finset.univ fun j : Fin (m + 1) => a (α, j) •
        R.Λ.line (finsuppSingle_7 (matrixInProof_90 l t w α)) ((j : ℕ) + 1))
      ((Finset.univ : Finset (Fin (m + 1))).card * (matrixInProof_19 * (C / (p : ℝ) ^ TrdegOverCondition))) := by
    intro α
    refine spanUniv_16 _ fun j => ?_
    refine (eqOrNeNNReal ((hD (α, j)).mono (div_le_div_of_nonneg_right (hci _) hpD.le)) _).mono ?_
    exact mul_le_mul_of_nonneg_right (hai _) hCD
  refine (spanUniv_16 _ inner).mono (le_of_eq ?_)
  ring

end ArtinLSeries.WittLinearExtension.ModuleRealization
