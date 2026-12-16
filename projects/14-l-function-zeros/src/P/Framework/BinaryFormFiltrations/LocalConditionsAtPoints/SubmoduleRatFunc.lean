module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.BaseChange

@[expose] public section

open Polynomial TensorProduct Matrix
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {m : ℕ}

def SpecialLinearGroupRatFuncCondition (s : OnePoint K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop := ∀ i j, g i j ∈ idealMvPowerSeries s
abbrev coeffEqSupport (g : SpecialLinearGroup (Fin 2) K) : SpecialLinearGroup (Fin 2) (RatFunc K) :=
  SpecialLinearGroup.map (algebraMap K (RatFunc K)) g
def ratFunc_34 (c : K) (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (aevalIdentity c ^ n) (pow_ne_zero n (aevalIdentityNeZero c))
def ratFunc_23 (K : Type) [Field K] (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero)

structure NullCondition {k : ℕ} (b : Fin k → K) (κ : Fin k → SpecialLinearGroup (Fin 2) K) (n : Fin k → ℕ) (G : ℕ)
    (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop where
  node : ∀ v, ∃ r, SpecialLinearGroupRatFuncCondition (b v : OnePoint K) r ∧ g = coeffEqSupport (κ v) * specialLinearGroup_2 (ratFunc_34 (b v) (n v)) * r
  off : ∀ s : K, (∀ v, s ≠ b v) → SpecialLinearGroupRatFuncCondition (s : OnePoint K) g
  infty : ∃ r, SpecialLinearGroupRatFuncCondition OnePoint.infty r ∧ g = r * specialLinearGroup_2 (ratFunc_23 K G)

structure InlCondition (K W : Type) [Field K] [AddCommGroup W] [Module K W] (m : ℕ) extends EndSpecialLinearGroupRangeRatFunc K W m where
  idem : ∀ i, π i * π i = π i
  supportIdentity : ∀ i j, i ≠ j → π i * π j = 0
  out : ∀ i ∉ Finset.Ico (-(m : ℤ)) m, π i = 0
  hAddEqMul : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ
  hBaseChangeIdentity : ∀ g, (ϱ (coeffEqSupport g)).1 = (ρ g).1.baseChange (RatFunc K)
  hRangeIdentity_3 : ∀ β, (ϱ (specialLinearGroup β)).1 = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • (V l).baseChange (RatFunc K)
  ratFunc_53 : ∀ t : (RatFunc K)ˣ, (ϱ (specialLinearGroup_2 t)).1 =
    ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (t : RatFunc K) ^ (-2 * i - 1) • (π i).baseChange (RatFunc K)
  hMem_12 : ∀ s g, SpecialLinearGroupRatFuncCondition s g → ∀ S, toEndSpecialLinearGroupRangeRatFunc.DerivationIntermediateFieldCondition S → ∀ w ∈ submoduleRatFunc_2 s S, (ϱ g).1 w ∈ submoduleRatFunc_2 s S
  specialLinearGroupRatFunc : ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
    (∀ i j, ElimIntDegreeCondition (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
    ∀ w x, OnePointSubmoduleCondition c w x → OnePointSubmoduleCondition c ((ϱ g).1 w) ((ρ g₀).1 x)

namespace InlCondition
variable (R : InlCondition K W m)
abbrev endRatFunc (i : ℤ) : Module.End (RatFunc K) (RatFunc K ⊗[K] W) := (R.π i).baseChange (RatFunc K)

theorem mulIdentity_705 (g g' : SpecialLinearGroup (Fin 2) (RatFunc K)) (w) :
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by
  rw [map_mul]; rfl
theorem endMulApply_2 : R.toEndSpecialLinearGroupRangeRatFunc.DerivationIntermediateFieldCondition ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem endMulApplyEq (i j : ℤ) (w) : R.endRatFunc i (R.endRatFunc j w) = if i = j then R.endRatFunc j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · rw [R.supportIdentity i j h, LinearMap.baseChange_zero]; rfl

theorem ratFuncIdentity_4 (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.endRatFunc i w = w) :
    (R.ϱ (specialLinearGroup_2 t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  have key : ∀ i', R.endRatFunc i' w = if i' = i then w else 0 := fun i' => by
    conv_lhs => rw [← h]
    rw [R.endMulApplyEq, h]
  simp only [R.ratFunc_53, LinearMap.sum_apply, LinearMap.smul_apply, key, smul_ite, smul_zero, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [← h]
    show 0 = _ • (R.π i).baseChange (RatFunc K) w
    rw [R.out i hi, LinearMap.baseChange_zero, LinearMap.zero_apply, smul_zero]

variable {R}
theorem nMembershipMem {c : K} {z : ℤ → Submodule K W} (hz : ∀ a, R.toEndSpecialLinearGroupRangeRatFunc.DerivationIntermediateFieldCondition (z a)) {g}
    (hg : SpecialLinearGroupRatFuncCondition (c : OnePoint K) g) {w} (hw : w ∈ submoduleRatFunc c z) : (R.ϱ g).1 w ∈ submoduleRatFunc c z :=
  nMembership_5 (R.ϱ g).1 (submoduleRatFunc c z) (fun a _ hr _ hx => aevalIdentityMembership_6 a
    (R.hMem_12 _ g hg _ (hz a) _ (submoduleSubsetSpanMem hr hx))) hw

theorem ratFuncMembership_3 {c : K} {z z' : ℤ → Submodule K W} {κ : SpecialLinearGroup (Fin 2) K} {n : ℕ}
    (hz : ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a + n * (2 * i + 1))) {w} (hw : w ∈ submoduleRatFunc c z) :
    (R.ϱ (coeffEqSupport κ * specialLinearGroup_2 (ratFunc_34 c n))).1 w ∈ submoduleRatFunc c z' := by
  refine nMembership_5 _ (submoduleRatFunc c z') (fun a r hr x hx => ?_) hw
  simp only [R.mulIdentity_705, R.ratFunc_53, R.hBaseChangeIdentity, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, LinearMap.baseChange_tmul]
  refine Submodule.sum_mem _ fun i _ => ?_
  have e : aevalIdentity c ^ (-a) * (ratFunc_34 c n : RatFunc K) ^ (-2 * i - 1) = aevalIdentity c ^ (-(a + n * (2 * i + 1))) := by
    rw [ratFunc_34, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (aevalIdentityNeZero c)]
    congr 1; ring
  rw [e]
  exact aevalIdentityMembership_3 _ hr (hz a i x hx)

variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

theorem offNode (hg : NullCondition b κ n G g) (hs : ∀ v a, R.toEndSpecialLinearGroupRangeRatFunc.DerivationIntermediateFieldCondition (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : mvPowerSeries_2 b z c w) (hi : R.endRatFunc i w = w) : mvPowerSeries_2 b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) where
  node v := by
    obtain ⟨r, hr, e⟩ := hg.node v
    rw [e, R.mulIdentity_705]
    exact ratFuncMembership_3 (hz v) (nMembershipMem (hs v) hr (hw.node v))
  off s hb := R.hMem_12 _ g (hg.off s hb) ⊤ R.endMulApply_2 _ (hw.off s hb)
  infty := by
    obtain ⟨r, hr, e⟩ := hg.infty
    have hX : (RatFunc.X : RatFunc K) ^ (c + G * (2 * i + 1)) * (ratFunc_23 K G : RatFunc K) ^ (-2 * i - 1) =
        RatFunc.X ^ c := by
      rw [ratFunc_23, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    have := R.hMem_12 _ r hr ⊤ R.endMulApply_2 _ hw.infty
    rw [map_smul] at this
    rwa [e, R.mulIdentity_705, R.ratFuncIdentity_4 _ hi, map_smul, smul_smul, hX]

variable (R b z) in
def submoduleRatFunc_3 (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, mvPowerSeries_2 b z (c - G * (2 * i + 1)) w ∧ R.endRatFunc i w = w}

theorem addMembership_29 (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    R.endRatFunc i w ∈ R.submoduleRatFunc_3 b z G (c + G * (2 * i + 1)) := by
  have key : gen b z c ≤ (R.submoduleRatFunc_3 b z G (c + G * (2 * i + 1))).comap (R.endRatFunc i) := by
    rw [gen, Submodule.span_le]
    intro u (hu : mvPowerSeries_2 b z c u)
    rw [SetLike.mem_coe, Submodule.mem_comap, submoduleRatFunc_3]
    refine Submodule.subset_span ⟨i, ?_, by rw [R.endMulApplyEq]; simp⟩
    rw [add_sub_cancel_right]
    exact hu.baseChangeImpl _ fun v a x hx => hπ v a i x hx
  exact key hw

theorem mulMembership_33 (hs : ∀ v a, R.toEndSpecialLinearGroupRangeRatFunc.DerivationIntermediateFieldCondition (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} {w}
    (hw : w ∈ R.submoduleRatFunc_3 b z G c) : (R.ϱ (specialLinearGroup_2 t * specialLinearGroup β)).1 w ∈ R.submoduleRatFunc_3 b z G c := by
  have key : R.submoduleRatFunc_3 b z G c ≤ (R.submoduleRatFunc_3 b z G c).comap (R.ϱ (specialLinearGroup_2 t * specialLinearGroup β)).1 := by
    conv_lhs => rw [submoduleRatFunc_3]
    rw [Submodule.span_le]
    rintro u ⟨i, hu, hui⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.mulIdentity_705, R.hRangeIdentity_3]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    have hc : R.endRatFunc (i + l) ((R.V l).baseChange (RatFunc K) u) = (R.V l).baseChange (RatFunc K) u := by
      have := congrArg (fun f : Module.End K W => f.baseChange (RatFunc K) u) (R.hAddEqMul i l)
      have hBaseChangeIdentity_6 : (R.π i).baseChange (RatFunc K) u = u := hui
      simpa only [LinearMap.baseChange_mul, Module.End.mul_apply, hBaseChangeIdentity_6] using this
    rw [R.ratFuncIdentity_4 t hc, submoduleRatFunc_3]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i + l, (hu.baseChangeImpl _ fun v a x hx =>
      (hs v a l).2 x hx).normLeSingle ?_, hc⟩)
    have : (0 : ℤ) ≤ G * l := by positivity
    linarith
  exact key hw

theorem mulMemGen (hg : NullCondition b κ n G g) (hs : ∀ v a, R.toEndSpecialLinearGroupRangeRatFunc.DerivationIntermediateFieldCondition (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    (R.ϱ (g * (specialLinearGroup_2 t * specialLinearGroup β))).1 (R.endRatFunc i w) ∈ gen b z' (c + G * (2 * i + 1)) := by
  have key : R.submoduleRatFunc_3 b z G (c + G * (2 * i + 1)) ≤ (gen b z' (c + G * (2 * i + 1))).comap (R.ϱ g).1 := by
    rw [submoduleRatFunc_3, Submodule.span_le]
    rintro u ⟨j, hu, hujImpl⟩
    have := offNode hg hs hz hu hujImpl
    rw [sub_add_cancel] at this
    exact Submodule.subset_span this
  rw [R.mulIdentity_705]
  exact key (mulMembership_33 hs t β (addMembership_29 hπ i hw))
end InlCondition

end ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
