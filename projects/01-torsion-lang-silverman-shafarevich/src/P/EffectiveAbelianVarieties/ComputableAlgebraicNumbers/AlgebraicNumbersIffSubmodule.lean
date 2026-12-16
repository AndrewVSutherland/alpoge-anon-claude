import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.IsAdmissible
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.EffectiveForm

namespace ExplicitAbelianVarieties

open Matrix Submodule ComputableAlgebraicNumbers.affineHeightIdeal ComputableAlgebraicNumbers.OptionToListOptionSomeIffTheory

section
variable {F ι : Type} [Field F] [Fintype ι] {R : Set (ι → F)}

theorem valueEqZero_206 {w : ι → F} : w ∈ span F R ↔ ∀ d, (∀ r ∈ R, d ⬝ᵥ r = 0) → d ⬝ᵥ w = 0 := by
  classical
  refine ⟨fun h d k => span_le (p := LinearMap.ker (dotProductBilin F F d)) |>.2 k h, fun h => by_contra fun o => ?_⟩
  obtain ⟨φ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem o inferInstance
  have e (v) : (fun i => φ (Pi.single i 1)) ⬝ᵥ v = φ v := by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm]
  exact h₁ (e w ▸ h _ fun r hr => (e r).trans (h₂.le (mem_map_of_mem (subset_span hr))))

theorem matrixIff_46 [DecidableEq ι] {W : Submodule F (ι → F)} : (∀ v, (∀ r ∈ R, v ⬝ᵥ r = 0) → v ∈ W) ↔
    ∃ P : Matrix ι ι F, ∀ i, P i ∈ span F R ∧ (fun j => (if j = i then 1 else 0) - P j i) ∈ W := by
  refine ⟨fun h => ?_, fun ⟨P, h⟩ v k => ?_⟩
  · let U : Submodule F (ι → F) := ⨅ r ∈ R, LinearMap.ker (dotProductBilin F F r)
    have mem (v) : v ∈ U ↔ ∀ r ∈ R, v ⬝ᵥ r = 0 := by simp [U, dotProduct_comm v]
    obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
    refine ⟨1 - LinearMap.toMatrix' (U.subtype ∘ₗ π), fun i => ⟨valueEqZero_206.2 fun d k => ?_, ?_⟩⟩
    · have := congrArg (·.1 i) (LinearMap.congr_fun hπ ⟨d, (mem d).2 k⟩)
      rw [dotProduct_comm]
      change ((1 - LinearMap.toMatrix' (U.subtype ∘ₗ π)) *ᵥ d) i = 0
      rw [sub_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec]
      exact sub_eq_zero.2 this.symm
    · convert h _ ((mem _).1 (π (Pi.single i 1)).2) using 2 with j
      simp [Matrix.one_apply]
  · convert W.sum_mem fun i (_ : i ∈ Finset.univ) => W.smul_mem (v i) (h i).2 using 1
    funext j
    have := valueEqZero_206.1 (h j).1 v k
    simp only [dotProduct] at this
    simp [mul_sub, this]

end

open GaloisIsCommMonObjOfIsProperOfTheory

theorem ofFnEqV {t : ℕ} (v : Fin t → AlgebraicNumbers) : matrixIdentity_127 t (List.ofFn v) = v := funext fun i => by simp [matrixIdentity_127]

theorem rangeIdentity_272 {t : ℕ} (f : ℕ → AlgebraicNumbers) : matrixIdentity_127 t ((List.range t).map f) = fun i : Fin t => f i :=
  funext fun i => by simp [matrixIdentity_127]

theorem rangeIdentity_225 (t : ℕ) (a b : List AlgebraicNumbers) :
    matrixIdentity_127 t a ⬝ᵥ matrixIdentity_127 t b = ((List.range t).map fun i => a.getD i 0 * b.getD i 0).sum :=
  Fin.sum_univ_eq_sum_range (fun i => a.getD i 0 * b.getD i 0) t

theorem matrixIdentityIff_2 {t : ℕ} {p : (Fin t → AlgebraicNumbers) → Prop} : (∀ v, p v) ↔ ∀ v, p (matrixIdentity_127 t v) :=
  ⟨fun h _ => h _, fun h v => ofFnEqV v ▸ h _⟩

theorem spanIffAlgebraicNumbers {t : ℕ} {w : List AlgebraicNumbers} {R : List (List AlgebraicNumbers)} :
    matrixIdentity_127 t w ∈ span AlgebraicNumbers (matrixIdentity_127 t '' {r | r ∈ R}) ↔ ∃ c : List (AlgebraicNumbers × List AlgebraicNumbers), (∀ x ∈ c, x.2 ∈ R) ∧
      ∀ i ∈ List.range t, w.getD i 0 = (c.map fun x => x.1 * x.2.getD i 0).sum := by
  refine ⟨fun h => ?_, fun ⟨c, h, e⟩ => ?_⟩
  · obtain ⟨n, a, r, e⟩ := mem_span_set'.1 h
    choose s hs mvPolynomialSubring using fun j => (r j).2
    refine ⟨List.ofFn fun j => (a j, s j), List.forall_mem_ofFn_iff.2 hs, fun i hi => ?_⟩
    simpa [← mvPolynomialSubring, matrixIdentity_127, List.sum_ofFn] using (congrFun e ⟨i, List.mem_range.1 hi⟩).symm
  · convert list_sum_mem (l := c.map fun x => x.1 • matrixIdentity_127 t x.2) (List.forall_mem_map.2 fun x hx =>
      (span AlgebraicNumbers (matrixIdentity_127 t '' {r | r ∈ R})).smul_mem _ (subset_span ⟨_, h x hx, rfl⟩)) using 1
    funext i
    simpa [matrixIdentity_127, Pi.list_sum_apply, Function.comp_def] using e i (List.mem_range.2 i.2)

theorem spanIffAlgebraicNumbers_2 {t : ℕ} {R S : List (List AlgebraicNumbers)} :
    (∀ v, (∀ r ∈ R, v ⬝ᵥ matrixIdentity_127 t r = 0) ↔ v ∈ span AlgebraicNumbers (matrixIdentity_127 t '' {r | r ∈ S})) ↔ ∃ P : List (List AlgebraicNumbers),
      (∀ i ∈ List.range t, matrixIdentity_127 t (P.getD i []) ∈ span AlgebraicNumbers (matrixIdentity_127 t '' {r | r ∈ R}) ∧
        matrixIdentity_127 t ((List.range t).map fun j => (if j = i then 1 else 0) - (P.getD j []).getD i 0) ∈
          span AlgebraicNumbers (matrixIdentity_127 t '' {r | r ∈ S})) ∧ ∀ r ∈ R, ∀ s ∈ S, matrixIdentity_127 t r ⬝ᵥ matrixIdentity_127 t s = 0 := by
  have k := matrixIff_46 (R := matrixIdentity_127 t '' {r | r ∈ R}) (W := span AlgebraicNumbers (matrixIdentity_127 t '' {r | r ∈ S}))
  simp only [rangeIdentity_272, List.mem_range]
  refine ⟨fun h => ?_, fun ⟨P, h, h'⟩ v => ⟨fun o => k.2 ⟨fun i => matrixIdentity_127 t (P.getD i []), fun i =>
    ⟨(h i i.2).1, ?_⟩⟩ v (Set.forall_mem_image.2 o), fun o r hr => (dotProduct_comm _ _).trans
      (valueEqZero_206.1 o _ (Set.forall_mem_image.2 (h' r hr)))⟩⟩
  · obtain ⟨P, hP⟩ := k.1 fun v o => (h v).1 fun r hr => o _ ⟨r, hr, rfl⟩
    refine ⟨List.ofFn fun i => List.ofFn (P i), fun i hi => ⟨?_, ?_⟩, fun r hr s hs =>
      (dotProduct_comm _ _).trans ((h _).2 (subset_span ⟨s, hs, rfl⟩) r hr)⟩
    · simpa [hi, ofFnEqV] using (hP ⟨i, hi⟩).1
    · simpa [hi, Fin.ext_iff] using (hP ⟨i, hi⟩).2
  · simp only [Fin.ext_iff]
    exact (h i i.2).2

variable [Primcodable AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass]

theorem computablePredGtSpan : ComputablePred fun x : ℕ × List AlgebraicNumbers × List (List AlgebraicNumbers) =>
    matrixIdentity_127 x.1 x.2.1 ∈ span AlgebraicNumbers (matrixIdentity_127 x.1 '' {r | r ∈ x.2.2}) := by
  have yes : ComputablePred fun y : (ℕ × List AlgebraicNumbers × List (List AlgebraicNumbers)) × List (AlgebraicNumbers × List AlgebraicNumbers) => (∀ x ∈ y.2, x.2 ∈ y.1.2.2) ∧
      ∀ i ∈ List.range y.1.1, y.1.2.1.getD i 0 = (y.2.map fun x => x.1 * x.2.getD i 0).sum := by pairInProof_28
  have no : ComputablePred fun y : (ℕ × List AlgebraicNumbers × List (List AlgebraicNumbers)) × List AlgebraicNumbers => ¬ ((∀ r ∈ y.1.2.2,
      matrixIdentity_127 y.1.1 y.2 ⬝ᵥ matrixIdentity_127 y.1.1 r = 0) → matrixIdentity_127 y.1.1 y.2 ⬝ᵥ matrixIdentity_127 y.1.1 y.1.2.1 = 0) := by
    simp only [rangeIdentity_225]
    pairInProof_28
  refine ComputablePred.computable_iff_re_compl_re'.2
    ⟨(rEPredGt_3 yes).of_eq fun x => (spanIffAlgebraicNumbers (t := x.1) (w := x.2.1) (R := x.2.2)).symm,
      (rEPredGt_3 no).of_eq fun x => ?_⟩
  rw [valueEqZero_206, matrixIdentityIff_2, not_forall]
  simp only [Set.forall_mem_image]
  rfl

theorem computablePredGtSpan_2 {A : Type} [Primcodable A] {t : A → ℕ} {w : A → List AlgebraicNumbers} {R : A → List (List AlgebraicNumbers)}
    (ht : Computable t) (hw : Computable w) (hR : Computable R) :
    ComputablePred fun a => matrixIdentity_127 (t a) (w a) ∈ span AlgebraicNumbers (matrixIdentity_127 (t a) '' {r | r ∈ R a}) :=
  (computablePredGt computablePredGtSpan (ht.pair (hw.pair hR)) :)

theorem algebraicNumbersIffSubmodule : ComputablePred fun x : ℕ × List (List AlgebraicNumbers) × List (List AlgebraicNumbers) => ∀ v : Fin x.1 → AlgebraicNumbers,
    (∀ r ∈ x.2.1, v ⬝ᵥ matrixIdentity_127 x.1 r = 0) ↔ v ∈ span AlgebraicNumbers (matrixIdentity_127 x.1 '' {r | r ∈ x.2.2}) := by
  have yes : ComputablePred fun y : (ℕ × List (List AlgebraicNumbers) × List (List AlgebraicNumbers)) × List (List AlgebraicNumbers) =>
      (∀ i ∈ List.range y.1.1, matrixIdentity_127 y.1.1 (y.2.getD i []) ∈ span AlgebraicNumbers (matrixIdentity_127 y.1.1 '' {r | r ∈ y.1.2.1}) ∧
        matrixIdentity_127 y.1.1 ((List.range y.1.1).map fun j => (if j = i then 1 else 0) - (y.2.getD j []).getD i 0) ∈
          span AlgebraicNumbers (matrixIdentity_127 y.1.1 '' {r | r ∈ y.1.2.2})) ∧
        ∀ r ∈ y.1.2.1, ∀ s ∈ y.1.2.2, matrixIdentity_127 y.1.1 r ⬝ᵥ matrixIdentity_127 y.1.1 s = 0 := by
    refine computablePredGt_2 (computablePredGt_3 ?_ (by fun_prop)) (by simp only [rangeIdentity_225]; pairInProof_28)
    refine computablePredGt_2 (computablePredGtSpan_2 (by fun_prop) (by fun_prop) (by fun_prop))
      (computablePredGtSpan_2 (by fun_prop) ?_ (by fun_prop))
    refine ComputableAlgebraicNumbers.affineHeightIdeal.map (by fun_prop) ?_
    exact computableGtSub_4 (ComputableAlgebraicNumbers.affineHeightIdeal.computableGt_2 (by pairInProof_28) (.const 1) (.const 0)) (by fun_prop)
  have no : ComputablePred fun y : (ℕ × List (List AlgebraicNumbers) × List (List AlgebraicNumbers)) × List AlgebraicNumbers => ¬ ((∀ r ∈ y.1.2.1,
      matrixIdentity_127 y.1.1 y.2 ⬝ᵥ matrixIdentity_127 y.1.1 r = 0) ↔ matrixIdentity_127 y.1.1 y.2 ∈ span AlgebraicNumbers (matrixIdentity_127 y.1.1 '' {r | r ∈ y.1.2.2})) :=
    (computablePredIff (by simp only [rangeIdentity_225]; pairInProof_28) (computablePredGtSpan_2 (by fun_prop) .snd (by fun_prop))).not
  exact ComputablePred.computable_iff_re_compl_re'.2 ⟨(rEPredGt_3 yes).of_eq fun x =>
    (spanIffAlgebraicNumbers_2 (t := x.1) (R := x.2.1) (S := x.2.2)).symm,
    (rEPredGt_3 no).of_eq fun x => by rw [matrixIdentityIff_2, not_forall]⟩

end ExplicitAbelianVarieties
