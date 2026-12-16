import P.PointedCurveHeights.ExpansionRingsOfCurves.ArithmeticSmoothCurveCondition

noncomputable section
namespace Arithmetic.SmoothCurve
open NumberField Height KaehlerDifferential

variable {F : Type} [Field F] [NumberField F] {C : SmoothCurve F}

def FieldInfinitePlaceCondition_3 (x : C.Point) (T : Set C.X) (m : ℕ) (h : ℝ) : Prop := ∀ (n : ℕ) (t : C.field) (s : Fin n → C.field)
  (a : Fin n → F) (c : InfinitePlace F → Fˣ) (c' : FinitePlace F → Fˣ), CoverXIdentityCondition x t → a ≠ 0 →
  (∀ i, s i • power F m (D F _ t) ∈ C.submoduleField_3 T m ∧ VanishesAt x.valuationLtOne_4 (s i - algebraMap F _ (a i))) →
  (∀ i σ, C.mass σ m ((c (InfinitePlace.mk σ) : F) • s i) t ≤ 1) →
  (∀ i v, IsLogarithmic (((c' v : F) • s i) • power F m (D F _ t)) v.1) → {v : FinitePlace F | v (c' v) ≠ 1}.Finite →
    logHeight a + (∑ v : InfinitePlace F, v.mult * Real.log (v (c v)) + ∑ᶠ v : FinitePlace F, Real.log (v (c' v))) ≤ h

omit [NumberField F] in
open CategoryTheory in
theorem VanishesAt.smul {y : C.X} {f : C.field} (h : VanishesAt y f) (c : F) : VanishesAt y (c • f) := by
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ y trivial).hom c * t,
    Ideal.mul_mem_left _ _ ht, ?_⟩
  rw [map_mul, Algebra.smul_def]
  exact congrArg (· * _) (C.X.presheaf.germ_stalkSpecializes_apply _ _ _)

theorem FieldInfinitePlaceCondition.rangeConditionImage {x : C.Point} {T : Set C.X} {m : ℕ} {h : ℝ} (H : FieldInfinitePlaceCondition x T m h) :
    FieldInfinitePlaceCondition_3 x T m h := by
  intro n t s a c c' ht ha hp hm hi hb
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 ha
  have : Nonempty (Fin n) := ⟨i₀⟩
  have key : ∀ v : AbsoluteValue F ℝ, ∃ i, a i ≠ 0 ∧ ⨆ i, v (a i) = v (a i) := fun v => by
    obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := fun i => v (a i))
    exact ⟨i, v.pos_iff.1 ((v.pos h₀).trans_le (e ▸ Finite.le_ciSup (fun i => v (a i)) i₀)), e.symm⟩
  choose i ne sup using key
  have smul (u : Fˣ) (v) : WittVectorMvPolynomialCondition x T m t ((u : F) • s (i v)) (u * a (i v)) :=
    ⟨smul_assoc (u : F) (s (i v)) (power F m (D F _ t)) ▸ Submodule.smul_mem _ _ (hp _).1,
      by simpa [smul_sub, Algebra.smul_def, mul_sub] using (hp (i v)).2.smul u, mul_ne_zero u.ne_zero (ne v)⟩
  have hf : {v : FinitePlace F | v (a (i v.1)) ≠ 1}.Finite :=
    (Set.finite_iUnion fun j : {j // a j ≠ 0} => FinitePlace.hasFiniteMulSupport j.2).subset
      fun v hvImpl => Set.mem_iUnion.2 ⟨⟨_, ne _⟩, hvImpl⟩
  have logLeNatAbs : ∀ {f : FinitePlace F → ℝ}, {v | f v ≠ 1}.Finite → (fun v => Real.log (f v)).HasFiniteSupport :=
    fun hf => hf.subset fun v hvImpl e => hvImpl (by simp [e])
  have matrixInProof : ∀ (v : InfinitePlace F) {x : F}, x ≠ 0 → 0 < v x := fun v _ => v.1.pos
  have fpImpl : ∀ (v : FinitePlace F) {x : F}, x ≠ 0 → 0 < v x := fun v _ => v.1.pos
  refine le_of_eq_of_le ?_ (H t _ _ _ _ ht (fun v => ⟨smul (c v) v.1, fun σ e => e ▸ hm _ σ⟩)
    (fun v => ⟨smul (c' v) v.1, hi _ v⟩) ((hf.union hb).subset fun v hvImpl => by by_contra e; simp_all))
  have e₁ : ∀ v : InfinitePlace F, ⨆ i, v (a i) = v (a (i v.1)) := fun v => sup v.1
  have e₂ : ∀ v : FinitePlace F, ⨆ i, v (a i) = v (a (i v.1)) := fun v => sup v.1
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq ha]
  simp only [e₁, e₂, map_mul]
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (matrixInProof v (ne _)) _).ne'
    (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun v => fpImpl v (ne _)).ne',
    Real.log_prod fun v _ => (pow_pos (matrixInProof v (ne _)) _).ne', Real.log_finprod fun v => fpImpl v (ne _)]
  simp only [fun v => Real.log_mul (matrixInProof v (c v).ne_zero).ne' (matrixInProof v (ne v.1)).ne',
    fun v => Real.log_mul (fpImpl v (c' v).ne_zero).ne' (fpImpl v (ne v.1)).ne', Real.log_pow, mul_add, Finset.sum_add_distrib]
  rw [finsum_add_distrib (logLeNatAbs hb) (logLeNatAbs hf)]
  ring

end Arithmetic.SmoothCurve
