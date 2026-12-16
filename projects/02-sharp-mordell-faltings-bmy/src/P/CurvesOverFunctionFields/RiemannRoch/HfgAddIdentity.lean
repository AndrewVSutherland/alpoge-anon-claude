import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace RangeNegProjectionAddProjectionEqTheory

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

private def FiniteDimensionalLinearMapCondition_2 (x : Module.End k V) : Prop := FiniteDimensional k (LinearMap.range x)

private theorem FiniteDimensionalLinearMapCondition_2.pivotInProof {x y : Module.End k V} (hy : FiniteDimensionalLinearMapCondition_2 y) : FiniteDimensionalLinearMapCondition_2 (x * y) := by
  unfold FiniteDimensionalLinearMapCondition_2 at *
  rw [Module.End.mul_eq_comp, LinearMap.range_comp]
  infer_instance

private theorem FiniteDimensionalLinearMapCondition_2.zXCondition {x y : Module.End k V} (hx : FiniteDimensionalLinearMapCondition_2 x) : FiniteDimensionalLinearMapCondition_2 (x * y) := by
  unfold FiniteDimensionalLinearMapCondition_2 at *
  rw [Module.End.mul_eq_comp]
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range y x)

private theorem FiniteDimensionalLinearMapCondition_2.add {x y : Module.End k V} (hx : FiniteDimensionalLinearMapCondition_2 x) (hy : FiniteDimensionalLinearMapCondition_2 y) :
    FiniteDimensionalLinearMapCondition_2 (x + y) := by
  unfold FiniteDimensionalLinearMapCondition_2 at *
  exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le x y)

private theorem FiniteDimensionalLinearMapCondition_2.existsCharZeroIsAlgClosed {x : Module.End k V} (hx : FiniteDimensionalLinearMapCondition_2 x) : FiniteDimensionalLinearMapCondition_2 (-x) := by
  unfold FiniteDimensionalLinearMapCondition_2 at *
  rw [LinearMap.range_neg]
  exact hx

private theorem FiniteDimensionalLinearMapCondition_2.intermediateFieldGt {x y : Module.End k V} (hx : FiniteDimensionalLinearMapCondition_2 x) (hy : FiniteDimensionalLinearMapCondition_2 y) :
    FiniteDimensionalLinearMapCondition_2 (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.existsCharZeroIsAlgClosed

private theorem unfoldSubmodule_6 {A W : Submodule k V} [FiniteDimensional k W] {z f q : Module.End k V}
    (hz : ∀ a ∈ A, z a = 0) (hq : ∀ v, q v ∈ A) (hf : ∀ a ∈ A, f a ∈ A ⊔ W) :
    FiniteDimensionalLinearMapCondition_2 (z * f * q) := by
  unfold FiniteDimensionalLinearMapCondition_2
  apply Submodule.finiteDimensional_of_le (S₂ := W.map z)
  rintro _ ⟨v, rfl⟩
  obtain ⟨a, ha, w, hw, h⟩ := Submodule.mem_sup.1 (hf _ (hq v))
  refine ⟨w, hw, ?_⟩
  simp only [Module.End.mul_apply]
  rw [← h, map_add, hz a ha, zero_add]

private theorem linearMapIdentity_45 (hT : SubmoduleFiniteDimensionalCondition_2) {x : Module.End k V} (W : Submodule k V)
    [FiniteDimensional k W] (hx : LinearMap.range x ≤ W) :
    linearMapTrace_2 x = LinearMap.trace k W
      (x.restrict (p := W) (q := W) (fun v _ => hx (LinearMap.mem_range_self x v))) :=
  (hT k V x W 1 (fun v _ => hx (LinearMap.mem_range_self x v)) inferInstance
    (fun v => by rw [pow_one]; exact hx (LinearMap.mem_range_self x v))).2

private theorem addIdentity_1206 (hT : SubmoduleFiniteDimensionalCondition_2) {x y : Module.End k V} (hx : FiniteDimensionalLinearMapCondition_2 x) (hy : FiniteDimensionalLinearMapCondition_2 y) :
    linearMapTrace_2 (x + y) = linearMapTrace_2 x + linearMapTrace_2 y := by
  unfold FiniteDimensionalLinearMapCondition_2 at hx hy
  have hxy : LinearMap.range (x + y) ≤ LinearMap.range x ⊔ LinearMap.range y :=
    LinearMap.range_add_le x y
  rw [linearMapIdentity_45 hT _ hxy, linearMapIdentity_45 hT (LinearMap.range x ⊔ LinearMap.range y) le_sup_left,
    linearMapIdentity_45 hT (LinearMap.range x ⊔ LinearMap.range y) le_sup_right, ← map_add]
  rfl

private theorem unfoldLinearMapEq (hT : SubmoduleFiniteDimensionalCondition_2) {x : Module.End k V} (hx : FiniteDimensionalLinearMapCondition_2 x) :
    linearMapTrace_2 (-x) = -linearMapTrace_2 x := by
  unfold FiniteDimensionalLinearMapCondition_2 at hx
  have hn : LinearMap.range (-x) ≤ LinearMap.range x := by rw [LinearMap.range_neg]
  rw [linearMapIdentity_45 hT _ hn, linearMapIdentity_45 hT (LinearMap.range x) le_rfl, ← map_neg]
  rfl

private theorem subIdentity_312 (hT : SubmoduleFiniteDimensionalCondition_2) {x y : Module.End k V} (hx : FiniteDimensionalLinearMapCondition_2 x) (hy : FiniteDimensionalLinearMapCondition_2 y) :
    linearMapTrace_2 (x - y) = linearMapTrace_2 x - linearMapTrace_2 y := by
  rw [sub_eq_add_neg, addIdentity_1206 hT hx hy.existsCharZeroIsAlgClosed, unfoldLinearMapEq hT hy, ← sub_eq_add_neg]

private theorem mulIdentity_870 (hT : SubmoduleFiniteDimensionalCondition_2) {x y : Module.End k V} (hy : FiniteDimensionalLinearMapCondition_2 y) :
    linearMapTrace_2 (x * y) = linearMapTrace_2 (y * x) := by
  unfold FiniteDimensionalLinearMapCondition_2 at hy
  have h1 : LinearMap.range (x * y) ≤ LinearMap.range y ⊔ (LinearMap.range y).map x := by
    rw [Module.End.mul_eq_comp, LinearMap.range_comp]
    exact le_sup_right
  have h2 : LinearMap.range (y * x) ≤ LinearMap.range y := by
    rw [Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  rw [linearMapIdentity_45 hT _ h1, linearMapIdentity_45 hT _ h2]
  let Y : ↥(LinearMap.range y ⊔ (LinearMap.range y).map x) →ₗ[k] ↥(LinearMap.range y) :=
    (y.domRestrict _).codRestrict _ (fun v => LinearMap.mem_range_self y v)
  let X : ↥(LinearMap.range y) →ₗ[k] ↥(LinearMap.range y ⊔ (LinearMap.range y).map x) :=
    (x.domRestrict _).codRestrict _ (fun v => Submodule.mem_sup_right (Submodule.mem_map_of_mem v.2))
  have e1 : (x * y).restrict (p := LinearMap.range y ⊔ (LinearMap.range y).map x)
      (q := LinearMap.range y ⊔ (LinearMap.range y).map x)
      (fun v _ => h1 (LinearMap.mem_range_self (x * y) v)) = X ∘ₗ Y := rfl
  have e2 : (y * x).restrict (p := LinearMap.range y) (q := LinearMap.range y)
      (fun v _ => h2 (LinearMap.mem_range_self (y * x) v)) = Y ∘ₗ X := rfl
  rw [e1, e2, LinearMap.trace_comp_comm']

private theorem mulEqZero_85 (hT : SubmoduleFiniteDimensionalCondition_2) {x y : Module.End k V}
    (h : FiniteDimensionalLinearMapCondition_2 x ∨ FiniteDimensionalLinearMapCondition_2 y) :
    FiniteDimensionalLinearMapCondition_2 (x * y - y * x) ∧ linearMapTrace_2 (x * y - y * x) = 0 := by
  rcases h with hx | hy
  · refine ⟨hx.zXCondition.intermediateFieldGt hx.pivotInProof, ?_⟩
    rw [subIdentity_312 hT hx.zXCondition hx.pivotInProof, mulIdentity_870 hT (x := y) hx, sub_self]
  · refine ⟨hy.pivotInProof.intermediateFieldGt hy.zXCondition, ?_⟩
    rw [subIdentity_312 hT hy.pivotInProof hy.zXCondition, mulIdentity_870 hT hy, sub_self]

private theorem mulIdentity_1532 (hT : SubmoduleFiniteDimensionalCondition_2) {A : Submodule k V} {p φ : Module.End k V}
    (hpid : ∀ v ∈ A, p v = v) (hφA : ∀ v, φ v ∈ A) (hr : FiniteDimensionalLinearMapCondition_2 (φ * p)) :
    FiniteDimensionalLinearMapCondition φ ∧ linearMapTrace_2 φ = linearMapTrace_2 (φ * p) := by
  unfold FiniteDimensionalLinearMapCondition_2 at hr
  have hSuppLogBound : ∀ u ∈ LinearMap.range (φ * p), u ∈ A := by
    rintro _ ⟨v, rfl⟩
    exact hφA _
  have hUMembership_3 : ∀ u ∈ LinearMap.range (φ * p), φ u ∈ LinearMap.range (φ * p) := fun u hu =>
    ⟨u, by rw [Module.End.mul_apply, hpid u (hSuppLogBound u hu)]⟩
  have hpowImpl : ∀ v, (φ ^ 2) v ∈ LinearMap.range (φ * p) := fun v =>
    ⟨φ v, by rw [pow_two, Module.End.mul_apply, Module.End.mul_apply, hpid _ (hφA v)]⟩
  obtain ⟨h1, h2⟩ := hT k V φ _ 2 hUMembership_3 hr hpowImpl
  refine ⟨h1, h2.trans ?_⟩
  rw [linearMapIdentity_45 hT (LinearMap.range (φ * p)) le_rfl]
  congr 1
  ext u
  simp only [LinearMap.restrict_apply, Module.End.mul_apply, hpid _ (hSuppLogBound _ u.2)]

private theorem isComplInProof_4 {A B X D : Submodule k V} (hX : IsCompl (A ⊓ B) X)
    (hD : IsCompl (A ⊔ B) D) : IsCompl A (B ⊓ X ⊔ D) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxA hxK
    obtain ⟨b, hb, d, hd, rfl⟩ := Submodule.mem_sup.1 hxK
    have hByIdentity_287 : d ∈ A ⊔ B := by
      have : d = (b + d) - b := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hb.1)
    have hd0Impl : d = 0 := Submodule.disjoint_def.1 hD.disjoint d hByIdentity_287 hd
    subst hd0Impl
    rw [add_zero] at hxA ⊢
    exact Submodule.disjoint_def.1 hX.disjoint b ⟨hxA, hb.1⟩ hb.2
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hvImpl : v ∈ A ⊔ B ⊔ D := by rw [hD.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, d, hd, rfl⟩ := Submodule.mem_sup.1 hvImpl
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    have hb' : b ∈ A ⊓ B ⊔ X := by rw [hX.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨c, hc, x, hx, rfl⟩ := Submodule.mem_sup.1 hb'
    have hxB : x ∈ B := by
      have : x = (c + x) - c := by abel
      rw [this]
      exact Submodule.sub_mem _ hb hc.2
    have : a + (c + x) + d = (a + c) + (x + d) := by abel
    rw [this]
    exact Submodule.add_mem_sup (Submodule.add_mem _ ha hc.1)
      (Submodule.add_mem_sup ⟨hxB, hx⟩ hd)

private theorem addIdentity_707 (A B : Submodule k V) [FiniteDimensional k ↥(A ⊓ B)]
    [FiniteDimensional k (V ⧸ (A ⊔ B))] :
    ∃ e t : Module.End k V, (∀ v, e v ∈ A) ∧ (∀ v ∈ A, e v = v) ∧ (∀ v, t v ∈ B) ∧
      (∀ v ∈ B, t v = v) ∧ FiniteDimensionalLinearMapCondition_2 (e + t - 1) := by
  obtain ⟨X, hX⟩ := Submodule.exists_isCompl (A ⊓ B)
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (A ⊔ B)
  have hA : IsCompl A (B ⊓ X ⊔ D) := isComplInProof_4 hX hD
  have hB : IsCompl B (A ⊓ X ⊔ D) :=
    isComplInProof_4 (by rwa [inf_comm]) (by rwa [sup_comm])
  have : FiniteDimensional k D :=
    LinearEquiv.finiteDimensional (Submodule.quotientEquivOfIsCompl _ _ hD)
  refine ⟨Submodule.projection A _ hA, Submodule.projection B _ hB,
    Submodule.projection_apply_mem hA, fun v hvImpl => Submodule.projection_apply_left hA ⟨v, hvImpl⟩,
    Submodule.projection_apply_mem hB, fun v hvImpl => Submodule.projection_apply_left hB ⟨v, hvImpl⟩, ?_⟩
  unfold FiniteDimensionalLinearMapCondition_2
  apply Submodule.finiteDimensional_of_le (S₂ := A ⊓ B ⊔ D)
  rintro _ ⟨v, rfl⟩
  have hvImpl := Submodule.projection_add_projection_eq_self hA v
  have hK := Submodule.projection_apply_mem hA.symm v
  have ha := Submodule.projection_apply_mem hA v
  obtain ⟨b, hb, d, hd, hbdImpl⟩ := Submodule.mem_sup.1 hK
  have ha' : Submodule.projection A _ hA v ∈ A ⊓ B ⊔ X := by
    rw [hX.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨c, hc, x, hx, hcx⟩ := Submodule.mem_sup.1 ha'
  have hxA : x ∈ A := by
    have : x = Submodule.projection A _ hA v - c := by rw [← hcx]; abel
    rw [this]
    exact Submodule.sub_mem _ ha hc.1
  have hvs : v = c + x + (b + d) := by rw [hcx, hbdImpl, hvImpl]
  have htc : Submodule.projection B _ hB c = c := Submodule.projection_apply_left hB ⟨c, hc.2⟩
  have htx : Submodule.projection B _ hB x = 0 :=
    (Submodule.projection_apply_eq_zero_iff hB).2 (Submodule.mem_sup_left ⟨hxA, hx⟩)
  have htbImpl : Submodule.projection B _ hB b = b := Submodule.projection_apply_left hB ⟨b, hb.1⟩
  have htd : Submodule.projection B _ hB d = 0 :=
    (Submodule.projection_apply_eq_zero_iff hB).2 (Submodule.mem_sup_right hd)
  have hvalImpl : (Submodule.projection A _ hA + Submodule.projection B _ hB - 1) v = c - d := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply]
    rw [← hcx]
    conv_lhs => rw [hvs]
    rw [map_add, map_add, map_add, htc, htx, htbImpl, htd]
    abel
  rw [hvalImpl]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left hc) (Submodule.mem_sup_right hd)

private theorem mulEqZero_52 (hT : SubmoduleFiniteDimensionalCondition_2) {e t f g : Module.End k V}
    (hfg : f * g = g * f) (htf : t * f * t = f * t) (eqnCutSubIff : t * g * t = g * t)
    (hε : FiniteDimensionalLinearMapCondition_2 (e + t - 1)) :
    FiniteDimensionalLinearMapCondition_2 (e * f * e * g - e * g * e * f) ∧ linearMapTrace_2 (e * f * e * g - e * g * e * f) = 0 := by
  have expand : ∀ σ ε : Module.End k V,
      (σ + ε) * f * (σ + ε) * g - (σ + ε) * g * (σ + ε) * f =
        (σ * f * σ * g - σ * g * σ * f) + ((σ * f) * (ε * g) - (ε * g) * (σ * f)) +
          ((σ * g) * (ε * f) - (ε * f) * (σ * g)) * (-1) + ((ε * f) * (ε * g) - (ε * g) * (ε * f)) := by
    intro σ ε
    noncomm_ring
  have hzeroImpl : (1 - t) * f * (1 - t) * g - (1 - t) * g * (1 - t) * f = 0 := by
    have h : (1 - t) * f * (1 - t) * g - (1 - t) * g * (1 - t) * f =
        (1 - t) * (f * g - g * f) - (f * t - t * f * t) * g + (g * t - t * g * t) * f := by
      noncomm_ring
    rw [h, hfg, htf, eqnCutSubIff]
    simp
  have he : e = (1 - t) + (e + t - 1) := by abel
  have hφ := expand (1 - t) (e + t - 1)
  rw [← he, hzeroImpl, zero_add] at hφ
  rw [hφ]
  obtain ⟨r1, t1⟩ := mulEqZero_85 hT (x := (1 - t) * f) (y := (e + t - 1) * g)
    (Or.inr hε.zXCondition)
  obtain ⟨r2, t2⟩ := mulEqZero_85 hT (x := (1 - t) * g) (y := (e + t - 1) * f)
    (Or.inr hε.zXCondition)
  obtain ⟨addBound, t3Impl⟩ := mulEqZero_85 hT (x := (e + t - 1) * f) (y := (e + t - 1) * g)
    (Or.inr hε.zXCondition)
  refine ⟨(r1.add r2.zXCondition).add addBound, ?_⟩
  rw [addIdentity_1206 hT (r1.add r2.zXCondition) addBound, addIdentity_1206 hT r1 r2.zXCondition, mul_neg_one,
    unfoldLinearMapEq hT r2, t1, t2, t3Impl]
  simp

private theorem mulIdentity_1342 (hT : SubmoduleFiniteDimensionalCondition_2) {p e f g : Module.End k V}
    (hee : e * e = e) (hep : e * p = p)
    (hdfImpl : FiniteDimensionalLinearMapCondition_2 ((p - e) * f * e)) (torsionPoints : FiniteDimensionalLinearMapCondition_2 ((p - e) * g * e))
    (hEqInProof_44 : FiniteDimensionalLinearMapCondition_2 (e * f * e * g - e * g * e * f)) :
    linearMapTrace_2 ((p * f * p * g - p * g * p * f) * e) = linearMapTrace_2 (e * f * e * g - e * g * e * f) := by
  have hee' : ∀ x, e * (e * x) = e * x := fun x => by rw [← mul_assoc, hee]
  have hed : e * (p - e) = p - e := by rw [mul_sub, hep, hee]
  have hMulEqMulAssoc_3 : ∀ x, e * ((p - e) * x) = (p - e) * x := fun x => by rw [← mul_assoc, hed]
  have split : (p * f * p * g - p * g * p * f) * e =
      (e * f * e * g - e * g * e * f) * e +
        ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) +
        (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) +
        ((p - e) * f * (p - e) * g * e - (p - e) * g * (p - e) * f * e) := by
    noncomm_ring
  have hMulIdentity_343 : FiniteDimensionalLinearMapCondition_2 ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) :=
    torsionPoints.pivotInProof.intermediateFieldGt torsionPoints.zXCondition
  have c1 : linearMapTrace_2 ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) = 0 := by
    rw [subIdentity_312 hT torsionPoints.pivotInProof torsionPoints.zXCondition, mulIdentity_870 hT torsionPoints,
      ← mulIdentity_870 hT (x := f * e) torsionPoints]
    have h1 : (p - e) * g * e * (e * f) = (p - e) * g * e * f := by simp only [mul_assoc, hee']
    have h2 : f * e * ((p - e) * g * e) = f * ((p - e) * g * e) := by simp only [mul_assoc, hMulEqMulAssoc_3]
    rw [h1, h2, mulIdentity_870 hT torsionPoints, sub_self]
  have hMulIdentity_380 : FiniteDimensionalLinearMapCondition_2 (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) :=
    hdfImpl.zXCondition.intermediateFieldGt hdfImpl.pivotInProof
  have c2 : linearMapTrace_2 (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) = 0 := by
    rw [subIdentity_312 hT hdfImpl.zXCondition hdfImpl.pivotInProof, mulIdentity_870 hT (x := e * g) hdfImpl,
      ← mulIdentity_870 hT (x := g * e) hdfImpl]
    have h1 : (p - e) * f * e * (e * g) = (p - e) * f * e * g := by simp only [mul_assoc, hee']
    have h2 : g * e * ((p - e) * f * e) = g * ((p - e) * f * e) := by simp only [mul_assoc, hMulEqMulAssoc_3]
    rw [h1, h2, mulIdentity_870 hT hdfImpl, sub_self]
  have h3 : (p - e) * f * (p - e) * g * e - (p - e) * g * (p - e) * f * e =
      ((p - e) * f * e) * ((p - e) * g * e) - ((p - e) * g * e) * ((p - e) * f * e) := by
    simp only [mul_assoc, hMulEqMulAssoc_3]
  obtain ⟨hDimBoundIdentity_2, c3Impl⟩ := mulEqZero_85 hT (x := (p - e) * f * e)
    (y := (p - e) * g * e) (Or.inl hdfImpl)
  rw [← h3] at hDimBoundIdentity_2 c3Impl
  have hMulEqZXCondition : FiniteDimensionalLinearMapCondition_2 ((e * f * e * g - e * g * e * f) * e) := hEqInProof_44.zXCondition
  have c0 : linearMapTrace_2 ((e * f * e * g - e * g * e * f) * e) = linearMapTrace_2 (e * f * e * g - e * g * e * f) := by
    rw [← mulIdentity_870 hT hEqInProof_44]
    congr 1
    simp only [mul_sub, mul_assoc, hee']
  rw [split, addIdentity_1206 hT ((hMulEqZXCondition.add hMulIdentity_343).add hMulIdentity_380) hDimBoundIdentity_2, addIdentity_1206 hT (hMulEqZXCondition.add hMulIdentity_343) hMulIdentity_380,
    addIdentity_1206 hT hMulEqZXCondition hMulIdentity_343, c0, c1, c2, c3Impl]
  simp

end RangeNegProjectionAddProjectionEqTheory

open RangeNegProjectionAddProjectionEqTheory in
theorem hfgAddIdentity : ArithmeticCondition_462 := by
  intro hT k V _ _ _ A B p f g hCoeffMemComap hpid _ _ hfB hgB hfg hWfImpl hTotalDegreeLeG
  obtain ⟨Wf, _, hfA⟩ := hWfImpl
  obtain ⟨DetSubmoduleCondition, _, hgA⟩ := hTotalDegreeLeG
  have hfg' : f * g = g * f := hfg
  obtain ⟨e, t, germInProof_15, hAddIdentity_460, htBImpl, hValueHb, hε⟩ := addIdentity_707 A B
  have hee : e * e = e := LinearMap.ext fun v => hAddIdentity_460 _ (germInProof_15 v)
  have hpe : p * e = e := LinearMap.ext fun v => hpid _ (germInProof_15 v)
  have hep : e * p = p := LinearMap.ext fun v => hAddIdentity_460 _ (hCoeffMemComap v)
  have htf : t * f * t = f * t := LinearMap.ext fun v => hValueHb _ (hfB _ (htBImpl v))
  have eqnCutSubIff : t * g * t = g * t := LinearMap.ext fun v => hValueHb _ (hgB _ (htBImpl v))
  have hkp : ∀ a ∈ A, (1 - p) a = 0 := fun a ha => by
    rw [LinearMap.sub_apply, Module.End.one_apply, hpid a ha, sub_self]
  have factorialInProof_2 : ∀ a ∈ A, (p - e) a = 0 := fun a ha => by
    rw [LinearMap.sub_apply, hpid a ha, hAddIdentity_460 a ha, sub_self]
  have ratFuncEqTop : FiniteDimensionalLinearMapCondition_2 ((1 - p) * f * p) := unfoldSubmodule_6 hkp hCoeffMemComap hfA
  have coeffIffRange : FiniteDimensionalLinearMapCondition_2 ((1 - p) * g * p) := unfoldSubmodule_6 hkp hCoeffMemComap hgA
  have hdfImpl : FiniteDimensionalLinearMapCondition_2 ((p - e) * f * e) := unfoldSubmodule_6 factorialInProof_2 germInProof_15 hfA
  have torsionPoints : FiniteDimensionalLinearMapCondition_2 ((p - e) * g * e) := unfoldSubmodule_6 factorialInProof_2 germInProof_15 hgA
  have hMulEqBy_240 : FiniteDimensionalLinearMapCondition_2 ((p * f * p * g - p * g * p * f) * p) := by
    have h : (p * f * p * g - p * g * p * f) * p =
        p * g * ((1 - p) * f * p) - p * f * ((1 - p) * g * p) + p * (f * g - g * f) * p := by
      noncomm_ring
    rw [h, hfg', sub_self, mul_zero, zero_mul, add_zero]
    exact ratFuncEqTop.pivotInProof.intermediateFieldGt coeffIffRange.pivotInProof
  have hφA : ∀ v, (p * f * p * g - p * g * p * f) v ∈ A := fun v => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    exact A.sub_mem (hCoeffMemComap _) (hCoeffMemComap _)
  show FiniteDimensionalLinearMapCondition (p * f * p * g - p * g * p * f) ∧ linearMapTrace_2 (p * f * p * g - p * g * p * f) = 0
  obtain ⟨hfin, htrImpl⟩ := mulIdentity_1532 hT hpid hφA hMulEqBy_240
  refine ⟨hfin, ?_⟩
  have step : linearMapTrace_2 ((p * f * p * g - p * g * p * f) * p) =
      linearMapTrace_2 ((p * f * p * g - p * g * p * f) * e) := by
    rw [← hpe, ← mul_assoc, ← mulIdentity_870 hT (x := e) hMulEqBy_240]
    congr 1
    simp only [mul_sub, sub_mul, ← mul_assoc, hep]
  obtain ⟨hEqInProof_44, hzeroImpl⟩ := mulEqZero_52 hT hfg' htf eqnCutSubIff hε
  rw [htrImpl, step, mulIdentity_1342 hT hee hep hdfImpl torsionPoints hEqInProof_44, hzeroImpl]

end Arithmetic.FunctionFieldCurves
