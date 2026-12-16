module

public import P.Framework.PointHyperplaneModels.SL2Representations.AddLeMax
import P.Framework.PointHyperplaneModels.SL2Representations.RatFuncDenom
import P.Framework.PointHyperplaneModels.SL2Representations.SpecialLinearGroupUnits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open Matrix TensorProduct
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]
structure EndSpecialLinearGroupRangeRatFunc (K W : Type) [Field K] [AddCommGroup W] [Module K W] (n : ℕ) where
  π : ℤ → Module.End K W
  U : ℕ → Module.End K W
  V : ℕ → Module.End K W
  ρ : SpecialLinearGroup (Fin 2) K →* (Module.End K W)ˣ
  hRangeIdentity_2 : ∀ α, (ρ (specialLinearGroup_3 α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • U l
  hRangeIdentity : ∀ β, (ρ (specialLinearGroup β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • V l
  hIcoIdentity : ∀ t : Kˣ, (ρ (specialLinearGroup_2 t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : K) ^ (-2 * i - 1) • π i
def ElimIntDegreeCondition (s : OnePoint K) (r : RatFunc K) : Prop :=
  s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0
def submoduleRatFunc_2 (s : OnePoint K) (S : Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ r x, ElimIntDegreeCondition s r ∧ x ∈ S ∧ w = r ⊗ₜ x}
def OnePointSubmoduleCondition (c : K) (w : RatFunc K ⊗[K] W) (x : W) : Prop :=
  ∃ w' ∈ submoduleRatFunc_2 (c : OnePoint K) (⊤ : Submodule K W), w = 1 ⊗ₜ x + (RatFunc.X - RatFunc.C c) • w'
private theorem iffElimIffOnePoint {s : OnePoint K} {r : RatFunc K} :
    ElimIntDegreeCondition s r ↔ r ∈ ContractIntDegreeNegTheory.idealMemAdjoin s :=
  ContractIntDegreeNegTheory.elimIff_6.symm
private theorem submoduleSubsetSpanMem {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W}
    (hr : r ∈ ContractIntDegreeNegTheory.idealMemAdjoin s) (hx : x ∈ S) : r ⊗ₜ x ∈ submoduleRatFunc_2 s S :=
  Submodule.subset_span ⟨r, x, iffElimIffOnePoint.2 hr, hx, rfl⟩
private theorem ratFuncMembership_4 {s : OnePoint K} {S : Submodule K W} (f : Module.Dual K W)
    {w : RatFunc K ⊗[K] W} (hw : w ∈ submoduleRatFunc_2 s S) :
    ContractIntDegreeNegTheory.signType_2 (RatFunc K) f w ∈ ContractIntDegreeNegTheory.idealMemAdjoin s := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r, x, hr, -, rfl⟩ := h
    rw [ContractIntDegreeNegTheory.signTypeIdentity_2]
    exact ContractIntDegreeNegTheory.ratFuncSmulEqCMulMem _ (iffElimIffOnePoint.1 hr)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul a _ _ h => rw [LinearMap.map_smul_of_tower]; exact ContractIntDegreeNegTheory.ratFuncSmulEqCMulMem a h
theorem OnePointSubmoduleCondition.isomorphicImpl {c : K} {w : RatFunc K ⊗[K] W} {x x' : W} (h : OnePointSubmoduleCondition c w x)
    (h' : OnePointSubmoduleCondition c w x') : x = x' := by
  obtain ⟨v, hvImpl, rfl⟩ := h
  obtain ⟨v', hv', e⟩ := h'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro f
  have e := congrArg (ContractIntDegreeNegTheory.signType_2 (RatFunc K) f) e
  simp only [map_add, map_smul, ContractIntDegreeNegTheory.signTypeIdentity_2, smul_eq_mul,
    RatFunc.smul_eq_C_mul, mul_one] at e
  refine ContractIntDegreeNegTheory.aEqZero_11 (sub_mem (ratFuncMembership_4 f hv') (ratFuncMembership_4 f hvImpl)) ?_
  rw [map_sub, map_sub]; linear_combination e
def EndSpecialLinearGroupRangeRatFunc.DerivationIntermediateFieldCondition {n : ℕ} (R : EndSpecialLinearGroupRangeRatFunc K W n) (S : Submodule K W) : Prop :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S
private theorem baseChangeMembership_2 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K}
    (hr : r ∈ ContractIntDegreeNegTheory.idealMemAdjoin s) {T : Module.End K W} (hT : ∀ x ∈ S, T x ∈ S)
    {w : RatFunc K ⊗[K] W} (hw : w ∈ submoduleRatFunc_2 s S) : r • T.baseChange (RatFunc K) w ∈ submoduleRatFunc_2 s S := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r', x, hr', hx, rfl⟩ := h
    rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]
    exact submoduleSubsetSpanMem (mul_mem hr (iffElimIffOnePoint.1 hr')) (hT x hx)
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add, smul_add]; exact add_mem h h'
  | smul a _ _ h => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ a h
private theorem rangeMembership_14 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K}
    (hr : r ∈ ContractIntDegreeNegTheory.idealMemAdjoin s) (N : ℕ) {T : ℕ → Module.End K W}
    (hT : ∀ l, ∀ x ∈ S, T l x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ submoduleRatFunc_2 s S) :
    (∑ l ∈ Finset.range N, r ^ l • (T l).baseChange (RatFunc K)) w ∈ submoduleRatFunc_2 s S := by
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun l _ => baseChangeMembership_2 (pow_mem hr l) (hT l) hw
private theorem OnePointSubmoduleCondition.aevalIff (c : K) : OnePointSubmoduleCondition c (0 : RatFunc K ⊗[K] W) 0 :=
  ⟨0, zero_mem _, by simp⟩
private theorem OnePointSubmoduleCondition.add {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W} (h : OnePointSubmoduleCondition c w x)
    (h' : OnePointSubmoduleCondition c w' x') : OnePointSubmoduleCondition c (w + w') (x + x') := by
  obtain ⟨v, hvImpl, rfl⟩ := h
  obtain ⟨v', hv', rfl⟩ := h'
  exact ⟨v + v', add_mem hvImpl hv', by rw [TensorProduct.tmul_add, smul_add]; abel⟩
private theorem OnePointSubmoduleCondition.baseChangeRatFunc_2 {c : K} (r : ContractIntDegreeNegTheory.idealMemAdjoin (c : OnePoint K))
    (T : Module.End K W) {w : RatFunc K ⊗[K] W} {x : W} (h : OnePointSubmoduleCondition c w x) :
    OnePointSubmoduleCondition c (r.1 • T.baseChange (RatFunc K) w) (ContractIntDegreeNegTheory.ev c r • T x) := by
  obtain ⟨v, hvImpl, rfl⟩ := h
  obtain ⟨r', hr', hr⟩ := ContractIntDegreeNegTheory.evalEqZero_17 r
  have key : r.1 ⊗ₜ[K] T x =
      1 ⊗ₜ (ContractIntDegreeNegTheory.ev c r • T x) + (RatFunc.X - RatFunc.C c) • (r' ⊗ₜ T x) := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', RatFunc.smul_eq_C_mul, mul_one,
      TensorProduct.smul_tmul', smul_eq_mul, ← add_tmul, ← hr]
  refine ⟨r' ⊗ₜ T x + r.1 • T.baseChange (RatFunc K) v, add_mem
    (submoduleSubsetSpanMem hr' Submodule.mem_top)
    (baseChangeMembership_2 r.2 (fun _ _ => Submodule.mem_top) hvImpl), ?_⟩
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one, key, smul_comm r.1, smul_add, add_assoc]
private theorem OnePointSubmoduleCondition.rootIff {c : K} (r : ContractIntDegreeNegTheory.idealMemAdjoin (c : OnePoint K)) (N : ℕ)
    (T : ℕ → Module.End K W) {w : RatFunc K ⊗[K] W} {x : W} (h : OnePointSubmoduleCondition c w x) :
    OnePointSubmoduleCondition c ((∑ l ∈ Finset.range N, r.1 ^ l • (T l).baseChange (RatFunc K)) w)
      ((∑ l ∈ Finset.range N, ContractIntDegreeNegTheory.ev c r ^ l • T l) x) := by
  induction N with
  | zero => simpa using OnePointSubmoduleCondition.aevalIff (W := W) c
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.add_apply]
    simpa [map_pow] using ih.add (h.baseChangeRatFunc_2 (r ^ N) (T N))
private theorem subgroupClosure_2 {A : Type} [CommRing A] [IsLocalRing A]
    {p : SpecialLinearGroup (Fin 2) A → Prop} (hl : ∀ a, p (specialLinearGroup_3 a)) (hu : ∀ a, p (specialLinearGroup a))
    (hm : ∀ g h, p g → p h → p (g * h)) (g : SpecialLinearGroup (Fin 2) A) : p g := by
  have h0 : specialLinearGroup_3 (0 : A) = 1 :=
    ContractIntDegreeNegTheory.gEqH_2 (by simp [ContractIntDegreeNegTheory.matrixIdentity_454, Matrix.one_fin_two])
  have hu0 : specialLinearGroup (0 : A) = 1 :=
    ContractIntDegreeNegTheory.gEqH_2 (by simp [ContractIntDegreeNegTheory.matrixIdentity_467, Matrix.one_fin_two])
  have hg : g ∈ Subgroup.closure (Set.range (specialLinearGroup_3 (A := A)) ∪ Set.range specialLinearGroup) := by
    rw [subgroupClosure]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩; exacts [hl a, hu a]
  | inv_mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [inv_eq_of_mul_eq_one_right
        (by rw [← ContractIntDegreeNegTheory.addEqMul_23, add_neg_cancel, h0])]
      exact hl (-a)
    · rw [inv_eq_of_mul_eq_one_right
        (by rw [← ContractIntDegreeNegTheory.addEqMul_18, add_neg_cancel, hu0])]
      exact hu (-a)
  | one => exact h0 ▸ hl 0
  | mul _ _ _ _ hx hy => exact hm _ _ hx hy
private theorem exists_liftImpl {s : OnePoint K} (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : ∀ i j, ElimIntDegreeCondition s (g i j)) :
    ∃ g' : SpecialLinearGroup (Fin 2) (ContractIntDegreeNegTheory.idealMemAdjoin s),
      SpecialLinearGroup.map (ContractIntDegreeNegTheory.idealMemAdjoin s).subtype g' = g := by
  let M : Matrix (Fin 2) (Fin 2) (ContractIntDegreeNegTheory.idealMemAdjoin s) :=
    fun i j => ⟨g i j, iffElimIffOnePoint.1 (hg i j)⟩
  have hM : (ContractIntDegreeNegTheory.idealMemAdjoin s).subtype.mapMatrix M = g := Matrix.ext fun _ _ => rfl
  refine ⟨⟨M, Subtype.ext ?_⟩, ContractIntDegreeNegTheory.gEqH_2 hM⟩
  show (ContractIntDegreeNegTheory.idealMemAdjoin s).subtype M.det = 1
  rw [RingHom.map_det, hM, g.2]
private def EndSpecialLinearGroupRangeRatFunc.rep {n : ℕ} (R : EndSpecialLinearGroupRangeRatFunc K W n) :
    ContractIntDegreeNegTheory.InlCondition K (Module.End K W) where
  ρ := R.ρ
  u := ⟨2 * n + 1, R.U, fun a => R.ρ (specialLinearGroup_3 a),
    fun a b => by rw [ContractIntDegreeNegTheory.addEqMul_23, map_mul], R.hRangeIdentity_2⟩
  v := ⟨2 * n + 1, R.V, fun a => R.ρ (specialLinearGroup a),
    fun a b => by rw [ContractIntDegreeNegTheory.addEqMul_18, map_mul], R.hRangeIdentity⟩
  hEqInProof_16 _ := rfl
  hEqInProof_19 _ := rfl
private def endInProof_10 (F : Type) [Field F] [Algebra K F] :
    F ⊗[K] Module.End K W →ₐ[F] Module.End F (F ⊗[K] W) :=
  Algebra.TensorProduct.lift (Algebra.ofId F _) (Module.End.baseChangeHom K F W)
    fun _ _ => Algebra.commute_algebraMap_left _ _
private theorem baseChangeIdentity_6 (F : Type) [Field F] [Algebra K F] (a : F) (T : Module.End K W) :
    endInProof_10 F (a ⊗ₜ T) = a • T.baseChange F := by simp only [endInProof_10, Algebra.smul_def]; rfl
private theorem EndSpecialLinearGroupRangeRatFunc.specialLinearGroupEqIco [Infinite K] {n : ℕ} (R : EndSpecialLinearGroupRangeRatFunc K W n) (F : Type)
    [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (Module.End F (F ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K F) g)).1 = (R.ρ g).1.baseChange F) ∧
      (∀ α, (ϱ (specialLinearGroup_3 α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • (R.U l).baseChange F) ∧
      (∀ β, (ϱ (specialLinearGroup β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange F) ∧
      ∀ t : Fˣ, (ϱ (specialLinearGroup_2 t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : F) ^ (-2 * i - 1) • (R.π i).baseChange F := by
  obtain ⟨ϱ, hl, hu, hd, hc⟩ := (EndSpecialLinearGroupRangeRatFunc.rep R).intermediateFieldEqAlgebraMap F
  refine ⟨(Units.map (endInProof_10 (K := K) (W := W) F : F ⊗[K] Module.End K W →* _)).comp ϱ,
    fun g => ?_, fun α => ?_, fun β => ?_, fun t => ?_⟩
  · simp [hc, baseChangeIdentity_6]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hl, ContractIntDegreeNegTheory.RangeSpecialLinearGroupData.isUnitUnitsEq,
      ContractIntDegreeNegTheory.RangeSpecialLinearGroupData.powerSeriesEqTeichmuller, MonoidHom.coe_coe, map_sum, baseChangeIdentity_6]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hu, ContractIntDegreeNegTheory.RangeSpecialLinearGroupData.isUnitUnitsEq,
      ContractIntDegreeNegTheory.RangeSpecialLinearGroupData.powerSeriesEqTeichmuller, MonoidHom.coe_coe, map_sum, baseChangeIdentity_6]; rfl
  · simp only [MonoidHom.comp_apply, Units.coe_map, hd, MonoidHom.coe_coe,
      (EndSpecialLinearGroupRangeRatFunc.rep R).sumIdentity_134 _ (fun i => -2 * i - 1) R.π R.hIcoIdentity t, map_sum, baseChangeIdentity_6,
      Units.val_zpow_eq_zpow_val]
theorem EndSpecialLinearGroupRangeRatFunc.intermediateFieldEqAlgebraMap [Infinite K] {n : ℕ} (R : EndSpecialLinearGroupRangeRatFunc K W n) :
    ∃ ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →*
        (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K (RatFunc K)) g)).1 =
          (R.ρ g).1.baseChange (RatFunc K)) ∧
      (∀ β, (ϱ (specialLinearGroup β)).1 =
        ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange (RatFunc K)) ∧
      (∀ t : (RatFunc K)ˣ, (ϱ (specialLinearGroup_2 t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n,
          (t : RatFunc K) ^ (-2 * i - 1) • (R.π i).baseChange (RatFunc K)) ∧
      (∀ s (g : SpecialLinearGroup (Fin 2) (RatFunc K)), (∀ i j, ElimIntDegreeCondition s (g i j)) →
        ∀ S, R.DerivationIntermediateFieldCondition S →
        ∀ w ∈ submoduleRatFunc_2 s S, (ϱ g).1 w ∈ submoduleRatFunc_2 s S) ∧
      ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K))
        (g₀ : SpecialLinearGroup (Fin 2) K),
        (∀ i j, ElimIntDegreeCondition (c : OnePoint K) (g i j) ∧
          g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
        ∀ w x, OnePointSubmoduleCondition c w x → OnePointSubmoduleCondition c ((ϱ g).1 w) ((R.ρ g₀).1 x) := by
  obtain ⟨ϱ, hc, hl, hu, hd⟩ := R.specialLinearGroupEqIco (RatFunc K)
  refine ⟨ϱ, hc, hu, hd, fun s g hg S hS => ?_, fun c g g₀ hg => ?_⟩
  · obtain ⟨g', rfl⟩ := exists_liftImpl g hg
    clear hg
    induction g' using subgroupClosure_2 with
    | hl a =>
      intro w hw; rw [ContractIntDegreeNegTheory.specialLinearGroupIdentity, hl]
      exact rangeMembership_14 a.2 _ (fun l => (hS l).1) hw
    | hu a =>
      intro w hw; rw [ContractIntDegreeNegTheory.specialLinearGroupIdentity_2, hu]
      exact rangeMembership_14 a.2 _ (fun l => (hS l).2) hw
    | hm g h hg hh =>
      intro w hw; rw [map_mul, map_mul, Units.val_mul, Module.End.mul_apply]; exact hg _ (hh w hw)
  · obtain ⟨g', rfl⟩ := exists_liftImpl g fun i j => (hg i j).1
    obtain rfl : g₀ = SpecialLinearGroup.map (ContractIntDegreeNegTheory.ev c) g' :=
      ContractIntDegreeNegTheory.gEqH_2 (Matrix.ext fun i j => (hg i j).2)
    clear hg
    induction g' using subgroupClosure_2 with
    | hl a =>
      intro w x h; simp only [ContractIntDegreeNegTheory.specialLinearGroupIdentity, hl, R.hRangeIdentity_2]; exact h.rootIff a _ _
    | hu a =>
      intro w x h; simp only [ContractIntDegreeNegTheory.specialLinearGroupIdentity_2, hu, R.hRangeIdentity]; exact h.rootIff a _ _
    | hm g h hg hh =>
      intro w x hw; simp only [map_mul, Units.val_mul, Module.End.mul_apply]
      exact hg _ _ (hh _ _ hw)
end ArithmeticProofFramework.ResidueGeometry
