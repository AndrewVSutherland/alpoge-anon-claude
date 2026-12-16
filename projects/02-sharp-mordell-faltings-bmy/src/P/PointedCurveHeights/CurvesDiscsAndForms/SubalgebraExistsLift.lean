import P.PointedCurveHeights.CurvesDiscsAndForms.SubalgebraConditionCondition

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.EqnLocallyOpensToBaseData

section
variable {F L : Type} [Field F] [Field L] [Algebra F L]

private def mvPolynomialInProof_91 : F⸨X⸩ →+* L⸨X⸩ where
  toFun x := x.map (algebraMap F L)
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := HahnSeries.map_mul (algebraMap F L).toNonUnitalRingHom
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

private theorem coeffIdentity_257 {K : Type} [Field K] {B : Subalgebra K K⸨X⸩} (c : K) (a : B)
    (n : ℤ) : ((c • a : B) : K⸨X⸩).coeff n = c * (a : K⸨X⸩).coeff n := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul]

private theorem mulMemSubmodule_36 {R S : Type} [CommRing R] [CommRing S] [Algebra L S] (j : R →+* S)
    {x y : S} (hx : x ∈ Submodule.span L (Set.range j)) (hy : y ∈ Submodule.span L (Set.range j)) :
    x * y ∈ Submodule.span L (Set.range j) := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, rfl⟩ := hz
    induction hy using Submodule.span_induction with
    | mem w hw => obtain ⟨c, rfl⟩ := hw; rw [← map_mul]; exact Submodule.subset_span ⟨_, rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add u v _ _ hu hvImpl => rw [mul_add]; exact add_mem hu hvImpl
    | smul r u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
  | zero => rw [zero_mul]; exact zero_mem _
  | add u v _ _ hu hvImpl => rw [add_mul]; exact add_mem hu hvImpl
  | smul r u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

variable {A : Subalgebra F F⸨X⸩} {A' : Subalgebra L L⸨X⸩} {j : A →+* A'}

private theorem AlgebraMapSubmoduleCondition.algebraMapIdentity_43 (hj : AlgebraMapSubmoduleCondition j) (c : F) (a : A) :
    j (c • a) = algebraMap F L c • j a := by
  apply Subtype.ext
  ext n
  rw [coeffIdentity_257, hj.1, hj.1, HahnSeries.map_coeff, HahnSeries.map_coeff,
    coeffIdentity_257, map_mul]

private theorem AlgebraMapSubmoduleCondition.linearIndependentGtPow (hj : AlgebraMapSubmoduleCondition j) {ι : Type} {b : ι → A}
    (hb : LinearIndependent F b) : LinearIndependent L (j ∘ b) := by
  rw [linearIndependent_iff'] at hb ⊢
  intro s g hg i hi
  have key : ∀ φ : Module.Dual F L, φ (g i) = 0 := by
    intro φ
    refine hb s (fun k => φ (g k)) ?_ i hi
    apply Subtype.ext
    ext n
    have h := congrArg (fun x : A' => φ ((x : L⸨X⸩).coeff n)) hg
    simp only [AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum, coeffIdentity_257,
      Function.comp_apply, hj.1, HahnSeries.map_coeff, map_sum, ZeroMemClass.coe_zero,
      HahnSeries.coeff_zero, map_zero] at h ⊢
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (g k), ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]
  exact (Module.forall_dual_apply_eq_zero_iff F (g i)).1 key

private theorem AlgebraMapSubmoduleCondition.yMemSubmodule_2 (hj : AlgebraMapSubmoduleCondition j) {ι : Type} (b : Module.Basis ι F A) (a : A) :
    j a ∈ Submodule.span L (Set.range (j ∘ b)) := by
  have ha : a ∈ Submodule.span F (Set.range b) := by rw [b.span_eq]; trivial
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [hj.algebraMapIdentity_43]; exact Submodule.smul_mem _ _ hx

private def AlgebraMapSubmoduleCondition.valuationEqOne_4 (hj : AlgebraMapSubmoduleCondition j) {ι : Type} (b : Module.Basis ι F A) : Module.Basis ι L A' :=
  Module.Basis.mk (hj.linearIndependentGtPow b.linearIndependent) (by
    rw [← hj.2]
    exact Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hj.yMemSubmodule_2 b a))

private theorem AlgebraMapSubmoduleCondition.powIdentity_66 (hj : AlgebraMapSubmoduleCondition j) {ι : Type} (b : Module.Basis ι F A) (i : ι) :
    hj.valuationEqOne_4 b i = j (b i) := by
  simp [AlgebraMapSubmoduleCondition.valuationEqOne_4]

private theorem AlgebraMapSubmoduleCondition.exists_liftImpl (hj : AlgebraMapSubmoduleCondition j) {T : Type} [CommRing T] [Algebra L T]
    (φ : A →+* T) (hφ : ∀ c, φ (algebraMap F A c) = algebraMap L T (algebraMap F L c)) :
    ∃ φ' : A' →ₐ[L] T, ∀ f, φ' (j f) = φ f := by
  let b := Module.Basis.ofVectorSpace F A
  let B := hj.valuationEqOne_4 b
  let ψ : A' →ₗ[L] T := B.constr ℕ (fun i => φ (b i))
  have hψ : ∀ a, ψ (j a) = φ a := by
    intro a
    have ha : a ∈ Submodule.span F (Set.range b) := by rw [b.span_eq]; trivial
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [← hj.powIdentity_66 b i, B.constr_basis]
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
    | smul c x _ hx =>
      rw [hj.algebraMapIdentity_43, LinearMap.map_smul, hx, Algebra.smul_def, ← hφ, Algebra.smul_def, map_mul]
  refine ⟨AlgHom.ofLinearMap ψ (by rw [← map_one j, hψ, map_one]) ?_, fun f => hψ f⟩
  intro x y
  have hB : ∀ x y, ψ (x * y) = ψ x * ψ y := by
    intro x y
    have := B.ext (f₁ := (LinearMap.mul L A').compr₂ ψ) (f₂ := (LinearMap.mul L T).compl₁₂ ψ ψ)
      (fun i => B.ext fun k => by
        simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply]
        rw [hj.powIdentity_66, hj.powIdentity_66, ← map_mul, hψ, hψ, hψ, map_mul])
    exact congrArg (fun f => f x y) this
  exact hB x y

private def subalgebraInProof_59 (A : Subalgebra F F⸨X⸩) : Subalgebra L L⸨X⸩ :=
  Algebra.adjoin L (mvPolynomialInProof_91 '' (A : Set F⸨X⸩))

private def subalgebraInProof_235 (A : Subalgebra F F⸨X⸩) : A →+* subalgebraInProof_59 (L := L) A :=
  (mvPolynomialInProof_91.comp A.val.toRingHom).codRestrict _ fun a => Algebra.subset_adjoin ⟨a, a.2, rfl⟩

private theorem subalgebraInProof_172 (A : Subalgebra F F⸨X⸩) :
    AlgebraMapSubmoduleCondition (subalgebraInProof_235 (L := L) A) := by
  refine ⟨fun f => rfl, ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    exact Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
  | algebraMap r =>
    have h1 : (⟨algebraMap L L⸨X⸩ r, Subalgebra.algebraMap_mem _ r⟩ : subalgebraInProof_59 (L := L) A) =
        r • subalgebraInProof_235 (L := L) A 1 := by
      rw [map_one]; apply Subtype.ext; simp [Algebra.algebraMap_eq_smul_one]
    rw [h1]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, rfl⟩)
  | add z w _ _ hz hw => exact add_mem hz hw
  | mul z w _ _ hz hw =>
    have h := mulMemSubmodule_36 (L := L) (subalgebraInProof_235 (L := L) A) hz hw
    exact h

end

theorem subalgebraExistsLift : EtaleCoordinatesCoordConstPrimesData := by
  intro F L _ _ _ A
  refine ⟨⟨_, subalgebraInProof_235 A, subalgebraInProof_172 A⟩, fun A' j hj => ?_⟩
  exact ⟨fun ι b hb => hj.linearIndependentGtPow hb, fun T _ _ φ hφ => hj.exists_liftImpl φ hφ⟩

end Arithmetic.MilnorWood.MarkedCurves.EqnLocallyOpensToBaseData
