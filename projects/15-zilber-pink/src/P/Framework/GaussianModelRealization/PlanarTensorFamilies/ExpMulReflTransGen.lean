module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules3
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.PolynomialBound2
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Pattern
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ExpBound

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (Vleft)

def ExpMulCondition (F F' : Flat) : Prop :=
  ∀ x : LabelledTensor EuclideanPlane, F'.val x = F.val { x with y := fun v => recInProof_2 (x.y v) }

def kroneckerMapTraceEnd.ExpMulCondition_2 (a : kroneckerMapTraceEnd) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace kroneckerMapTraceEnd
variable (F : Flat) {G : ℝ} {a b c : kroneckerMapTraceEnd}

private theorem aevalIdentityIdentity_6 {V : Type} [Fintype V] [DecidableEq V] (y : V → EuclideanPlane) : F.g y = Vleft y := by
  cases isEmpty_or_nonempty V
  · rw [TensorValuation.g, F.const] <;> simp [Flat.Vleft]
  · exact F.vleftIdentity y

theorem valueNonneg_16 (G : ℝ) (a : kroneckerMapTraceEnd) : 0 ≤ a.ex F G := by
  unfold ex; split_ifs <;> positivity

theorem expIdentity_20 (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.zMod_7 F / G) := by
  simp [ex, h]
theorem valueEqZero_147 (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := by
  simp [ex, h]

theorem expBound_157 (hG : 0 < G) {s : ℝ} (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.zMod_7 F ≤ b.zMod_7 F + s) :
    a.ex F G ≤ b.ex F G * Real.exp (s / G) := by
  by_cases ha : a.T = 0
  · rw [valueEqZero_147 F G ha]; exact mul_nonneg (valueNonneg_16 F G b) (Real.exp_pos _).le
  obtain ⟨hb, hle⟩ := h ha
  rw [expIdentity_20 F G ha, expIdentity_20 F G hb, ← Real.exp_add, Real.exp_le_exp, ← add_div]
  gcongr

theorem expBoundLe (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.zMod_7 F ≤ b.zMod_7 F) :
    a.ex F G ≤ b.ex F G := by
  simpa using expBound_157 F hG (s := 0) (by simpa using h)

theorem valuePos_29 (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := by
  rw [expIdentity_20 F G h]; exact Real.exp_pos _
theorem powIdentity_34 (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : kroneckerMapTraceEnd) :
    a.ex F G' = a.ex F G ^ (G / G') := by
  by_cases ha : a.T = 0
  · rw [valueEqZero_147 F _ ha, valueEqZero_147 F _ ha, Real.zero_rpow (div_pos hG hG').ne']
  rw [expIdentity_20 F _ ha, expIdentity_20 F _ ha, ← Real.exp_mul]
  congr 1; field_simp

theorem zModIdentity_21 (a : kroneckerMapTraceEnd) (c : ℝ) : (a.up c).zMod_7 F = a.zMod_7 F + c := by
  exact (add_assoc _ _ _).symm
theorem expIdentity_8 (a : kroneckerMapTraceEnd) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  by_cases ha : a.T = 0
  · rw [valueEqZero_147 F G ha, valueEqZero_147 F G (a := a.up c) ha, mul_zero]
  rw [expIdentity_20 F G ha, expIdentity_20 F G (a := a.up c) ha, zModIdentity_21, ← Real.exp_add, add_div,
    add_comm]

theorem ZXCondition.reflImpl (a : kroneckerMapTraceEnd) : a.ZXCondition a := Relation.ReflTransGen.refl
theorem ZXCondition.trans (h : a.ZXCondition b) (h' : b.ZXCondition c) : a.ZXCondition c := Relation.ReflTransGen.trans h h'
theorem MatrixTranslateIsSymmPhaseCases.evalDistinct (h : a.MatrixTranslateIsSymmPhaseCases b) : a.ZXCondition b := Relation.ReflTransGen.single h

theorem ZXCondition.locComapSubmodule (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.supportLeUniv z ≤ b.supportLeUniv fun v => r v (z (h v))) : a.ZXCondition b :=
  (IteNeRightIffFlatTheory.MatrixTranslateIsSymmPhaseCases.locComapSubmodule h hy f r hT hw).evalDistinct

private theorem ZXCondition.both (h : a.ZXCondition b) (h0 : a.T ≠ 0) : b.T ≠ 0 ∧ a.zMod_7 F ≤ b.zMod_7 F := by
  induction h with
  | refl => exact ⟨h0, le_rfl⟩
  | tail _ hs ih =>
    exact ⟨IteNeRightIffFlatTheory.MatrixTranslateIsSymmPhaseCases.lamNeZero hs ih.1, ih.2.trans (IteNeRightIffFlatTheory.MatrixTranslateIsSymmPhaseCases.zModBound F hs ih.1)⟩

theorem ZXCondition.zModBound (h : a.ZXCondition b) (h0 : a.T ≠ 0) : a.zMod_7 F ≤ b.zMod_7 F := (h.both F h0).2
theorem ZXCondition.sumLeCard (h : a.ZXCondition b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  expBoundLe F hG (h.both F)
theorem TotalDegreeTopCondition.sumLeCard (h : a.TotalDegreeTopCondition b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  expBoundLe F hG fun h0 =>
    ⟨IteNeRightIffFlatTheory.TotalDegreeTopCondition.lamNeZero h h0, IteNeRightIffFlatTheory.TotalDegreeTopCondition.zModBound F h h0⟩

theorem submatrixIdentity_7 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).zMod_7 F = a.zMod_7 F + b.zMod_7 F :=
  IteNeRightIffFlatTheory.submatrixIdentity_7 F ha hb
theorem mulIdentity_46 (a b : kroneckerMapTraceEnd) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [valueEqZero_147 F G ha, zero_mul, valueEqZero_147]
    funext z; show a.T _ * b.T _ = (0 : ℚ); rw [ha]; exact zero_mul _
  by_cases hb : b.T = 0
  · rw [valueEqZero_147 F G hb, mul_zero, valueEqZero_147]
    funext z; show a.T _ * b.T _ = (0 : ℚ); rw [hb]; exact mul_zero _
  rw [expIdentity_20 F G ha, expIdentity_20 F G hb,
    expIdentity_20 F G (IteNeRightIffFlatTheory.valueNeZero_20 ha hb), submatrixIdentity_7 F ha hb, add_div, Real.exp_add]

theorem zModEqVleft {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → EuclideanPlane) : (mvPolynomialIdentity M y).zMod_7 F = Vleft y * Real.log (Fintype.card M) := by
  classical
  have hT : (mvPolynomialIdentity M y).T = equalityTensor univ := by
    funext (z : V → M); simp only [mvPolynomialIdentity, equalityTensor]
    congr 1; exact propext ⟨fun h u _ v _ => h u v, fun h u v => h u (mem_univ _) v (mem_univ _)⟩
  have h0 : (mvPolynomialIdentity M y).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary M,
    (by simp [hT, equalityTensor] : (mvPolynomialIdentity M y).T (fun _ => Classical.arbitrary M) = 1).trans_ne one_ne_zero⟩
  rw [zMod_7, show (mvPolynomialIdentity M y).wt = 0 from rfl, GNonnegMonoGNonnegData.sSupIdentity_2 _ h0, hT]
  exact (add_zero _).trans ((F.mvPolynomialIdentity (A := M) y).trans (by rw [aevalIdentityIdentity_6]))

theorem hasSumGtFactorial {ι : Type} [Fintype ι] (a : kroneckerMapTraceEnd) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G)
    (h : Vleft a.y ≤ G) : (a.evalIffShift (∑ i, T i)).ex F G ≤ ∑ i, (a.evalIffShift (T i)).ex F G := by
  by_cases hs : ∑ i, T i = 0
  · exact (valueEqZero_147 (a := a.evalIffShift _) F G hs).trans_le (sum_nonneg fun i _ => valueNonneg_16 F G _)
  have e : ∀ U, U ≠ 0 → (a.evalIffShift U).ex F G =
      Real.exp ((polynomialGNonneg F.toTensorValuation a.y).sSupInProof_2 U a.wt / G) * Real.exp (a.finsuppStrictBound / G) := fun U hU => by
    rw [expIdentity_20 F G hU, ← Real.exp_add, ← add_div]; rfl
  rw [e _ hs]
  refine (mul_le_mul_of_nonneg_right (GNonnegMonoGNonnegData.expDistinct _ T a.wt (by simpa [polynomialGNonneg, aevalIdentityIdentity_6] using h)
    hG hs) (Real.exp_pos _).le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun m hm => (e _ (mem_filter.1 hm).2).ge).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => valueNonneg_16 F G _

open Classical in
theorem sumBound_33 {M : Type} [Fintype M] (a : kroneckerMapTraceEnd) (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : a.ExpMulCondition_2 S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ Vleft fun v : S => a.y v) :
    ∑ m, (a.evalIffShift fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  by_cases ha : a.T = 0
  · rw [valueEqZero_147 F G ha]
    exact (sum_eq_zero fun m _ => valueEqZero_147 F G (by
      funext x; show ite _ _ _ = (0 : ℚ); split_ifs <;> [exact congr_fun ha x; rfl])).le
  rw [expIdentity_20 F G ha, ← Fintype.sum_subtype_add_sum_subtype
    (fun m => (fun x => if c v₀ (x v₀) = m then a.T x else 0) = 0)]
  rw [Fintype.sum_eq_zero _ fun m => valueEqZero_147 F G m.2, zero_add]
  exact (sum_congr rfl fun m _ => expIdentity_20 F G m.2).trans_le
    (IteNeRightIffFlatTheory.expBound_52 F a S c hc h₀ hG h Subtype.val (fun i => i.2) Subtype.val_injective)

theorem expBound_16 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : kroneckerMapTraceEnd) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.ExpMulCondition_2 S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → EuclideanPlane) (hG : 0 < G) :
    (a.recGt v₀ (c v₀) q).ex F G ≤ a.ex F G * Real.exp ((Vleft (Sum.elim (fun v : S => a.y v) q) -
      Vleft fun v : S => a.y v) * Real.log (Fintype.card M) / G) := by
  refine expBound_157 F hG fun h0 => ?_
  have ha : a.T ≠ 0 := fun ha => h0 (by
    funext z; unfold recGt; dsimp only; rw [ha]; split <;> rfl)
  exact ⟨ha, IteNeRightIffFlatTheory.vleftBound_5 F a v₀ q c ha S hc h₀⟩

theorem evalDistinct_6 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : kroneckerMapTraceEnd) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → EuclideanPlane) : a.ZXCondition (a.recGt v₀ c q) :=
  (IteNeRightIffFlatTheory.inrInlUniv a v₀ c q).evalDistinct

theorem expBound_64 {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M]
    [MulAction.IsPretransitive Γ M] [Fintype Q] [DecidableEq Q] (a : kroneckerMapTraceEnd)
    (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M)
    (hc : ∀ g x, c (ρ v₀ g x) = g • c x) (q : Q → EuclideanPlane) (hG : 0 < G) :
    a.ex F G * Real.exp ((Vleft (Sum.elim a.y q) - Vleft a.y) * Real.log (Fintype.card M) / G) ≤
      (a.recGt v₀ c q).ex F G := by
  by_cases ha : a.T = 0
  · simpa [valueEqZero_147 F G ha] using valueNonneg_16 F G _
  obtain ⟨x, -⟩ := Function.ne_iff.1 ha
  have key := IteNeRightIffFlatTheory.vleftBound_6 F a v₀ q (Function.update (fun _ _ => c (x v₀)) v₀ c) ρ ha
    hT hw (by simpa using hc)
  simp only [Function.update_self] at key
  rw [mul_comm, ← expIdentity_8]
  exact expBoundLe F hG fun _ =>
    ⟨IteNeRightIffFlatTheory.MatrixTranslateIsSymmPhaseCases.lamNeZero (IteNeRightIffFlatTheory.inrInlUniv a v₀ c q) ha, by rw [zModIdentity_21]; exact key⟩

theorem zModBound_16 {M : Type} [Fintype M] (a : kroneckerMapTraceEnd) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → kroneckerMapTraceEnd)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.recInProof_3 v₀ fun x => (Y (c x)).zMod_7 F).ex F G ≤ (a.recInl_2 v₀ c Y).ex F G := by
  by_cases ha : a.T = 0
  · rw [valueEqZero_147 F G (a := a.recInProof_3 _ _) ha]; exact valueNonneg_16 F G _
  exact expBoundLe F hG fun _ =>
    ⟨IteNeRightIffFlatTheory.valueNeZero_149 v₀ c ha hY, IteNeRightIffFlatTheory.zModBound_14 F v₀ c ha hY⟩

open Classical in
theorem zModBound_8 {M : Type} [Fintype M] (a : kroneckerMapTraceEnd) (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : a.ExpMulCondition_2 S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → kroneckerMapTraceEnd) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.recInl_2 v₀ (c v₀) Y).ex F G ≤ (a.recInProof_3 v₀ fun x => (Y (c v₀ x)).zMod_7 F).ex F G *
      Real.exp ((Vleft (Sum.elim (fun v : S => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) -
        Vleft fun v : S => a.y v) * Real.log (Fintype.card M) / G) := by
  by_cases ha : a.T = 0
  · rw [valueEqZero_147 F G (a := a.recInl_2 _ _ _) (by
    funext z; show a.T _ * _ = (0 : ℚ); rw [ha]; exact zero_mul _)]
    exact mul_nonneg (valueNonneg_16 F G _) (Real.exp_pos _).le
  have hs := IteNeRightIffFlatTheory.recGtInl v₀ (c v₀) (fun p : Σ m, (Y m).V => (Y p.1).y p.2)
    fun x => (Y (c v₀ x)).zMod_7 F
  have h1 := IteNeRightIffFlatTheory.MatrixTranslateIsSymmPhaseCases.lamNeZero (IteNeRightIffFlatTheory.inrInlUniv a v₀ (c v₀)
    fun p : Σ m, (Y m).V => (Y p.1).y p.2) ha
  refine (expBoundLe F hG fun _ => ⟨IteNeRightIffFlatTheory.MatrixTranslateIsSymmPhaseCases.lamNeZero hs h1,
    (IteNeRightIffFlatTheory.zModLeRecGt F v₀ (c v₀) ha hY).trans (IteNeRightIffFlatTheory.MatrixTranslateIsSymmPhaseCases.zModBound F hs h1)⟩).trans
    (expBound_16 F (a.recInProof_3 v₀ _) S c hc h₀ (fun p : Σ m, (Y m).V => (Y p.1).y p.2) hG)

theorem addLePow_11 (a : kroneckerMapTraceEnd) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hG : 0 < G) :
    (a.leftInvSourceEq ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.leftInvSourceEq y w c).ex F G ^ (1 - θ) * (a.leftInvSourceEq y' w' c').ex F G ^ θ := by
  by_cases ha : a.T = 0
  · rw [show ∀ y w c, (a.leftInvSourceEq y w c).ex F G = 0 from fun _ _ _ => valueEqZero_147 F G ha]
    exact mul_nonneg (Real.rpow_nonneg (valueNonneg_16 F G _) _) (Real.rpow_nonneg (valueNonneg_16 F G _) _)
  have hvImpl := (sSupGt F ha).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w'))
    (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hvImpl
  have E : ∀ y w c, (a.leftInvSourceEq y w c).ex F G = Real.exp (((polynomialGNonneg F.toTensorValuation y).sSupInProof_2 a.T w + c) / G) :=
    fun _ _ _ => expIdentity_20 F G ha
  rw [E, E, E, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
    Real.exp_le_exp, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  gcongr ?_ / _
  linarith

theorem evalIffEqZMod_2 (hF : F.IsPositivelyHomogeneous) (a : kroneckerMapTraceEnd) {t : ℝ} (ht : 0 ≤ t) : (a.evalIff t).zMod_7 F = t * a.zMod_7 F := by
  rw [zMod_7, zMod_7, mul_add, ← sSupIdentity_10 F hF a.y a.wt ht]; rfl
theorem evalIffIdentity_4 (hF : F.IsPositivelyHomogeneous) (a : kroneckerMapTraceEnd) {t : ℝ} (ht : 0 < t) :
    (a.evalIff t).ex F (t * G) = a.ex F G := by
  by_cases ha : a.T = 0
  · rw [valueEqZero_147 F _ ha, valueEqZero_147 F _ (a := a.evalIff t) ha]
  rw [expIdentity_20 F _ ha, expIdentity_20 F _ (a := a.evalIff t) ha, evalIffEqZMod_2 F hF a ht.le,
    mul_div_mul_left _ _ ht.ne']

theorem shiftEqZMod (a : kroneckerMapTraceEnd) (h : a.T ≠ 0) (c : EuclideanPlane) : (a.shift c).zMod_7 F = a.zMod_7 F := by
  exact congrArg (· + a.finsuppStrictBound) (sSupIdentity_9 F a.y a.wt c)

theorem zModIdentity_65 {F F' : Flat} (h : ExpMulCondition F F') (a : kroneckerMapTraceEnd) : a.zMod_7 F' = a.matrixGeneralLinearGroup.zMod_7 F := by
  simp only [zMod_7, matrixGeneralLinearGroup, leftInvSourceEq, GNonnegMonoGNonnegData.sSupInProof_2, polynomialGNonneg, h _]
  rfl
end kroneckerMapTraceEnd

theorem existsFlat (F : Flat) (h : F.IsPositivelyHomogeneous) : ∃ F' : Flat, F'.IsPositivelyHomogeneous ∧ ExpMulCondition F F' :=
  existsFlat_3 F h
theorem ExpMulCondition.symm {F F' : Flat} (h : ExpMulCondition F F') : ExpMulCondition F' F := by
  intro x
  have r : ∀ p : EuclideanPlane, recInProof_2 (recInProof_2 p) = p := fun p => by ext i; fin_cases i <;> simp [recInProof_2]
  rw [h]; cases x; simp [r]

end ArithmeticProofFramework.FlatRealization
