module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.LogForms
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.MvPolynomial
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.HeightEqFinrank
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.CardEqSubmodule
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.LogHeightBound
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_7
open NumberField Height Module MvPolynomial

def CorollariesLogCotangentCarrier_2 (r d : ℕ) : Type := {e : Fin (r + 1) → Fin (d + 1) // ∑ l, (e l : ℕ) = d}

instance (r d : ℕ) : Fintype (CorollariesLogCotangentCarrier_2 r d) := by unfold CorollariesLogCotangentCarrier_2; infer_instance

def CorollariesLogCotangentCarrier_2.finsuppEquivFunOnFinite_4 {r d : ℕ} (e : CorollariesLogCotangentCarrier_2 r d) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (e.1 l : ℕ)

theorem cardLePow_63 (r d : ℕ) : Fintype.card (CorollariesLogCotangentCarrier_2 r d) ≤ (d + 1) ^ (r + 1) := by
  unfold CorollariesLogCotangentCarrier_2
  exact (Fintype.card_subtype_le _).trans (by simp)

def mvPolynomialInProof_32 {F : Type} [Field F] {r d : ℕ} (w : CorollariesLogCotangentCarrier_2 r d → F) : MvPolynomial (Fin (r + 1)) F :=
  ∑ e, monomial e.finsuppEquivFunOnFinite_4 (w e)

section lawInProof_8
variable {F : Type} [Field F] {r d : ℕ}

theorem aevalEqAlgebraMap_28 {E : Type} [Field E] [Algebra F E] (w : CorollariesLogCotangentCarrier_2 r d → F) (x : Fin (r + 1) → E) :
    aeval x (mvPolynomialInProof_32 w) = ∑ e, algebraMap F E (w e) * ∏ l, x l ^ (e.1 l : ℕ) := by
  simp only [mvPolynomialInProof_32, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem CorollariesLogCotangentCarrier_2.degreeEqD (e : CorollariesLogCotangentCarrier_2 r d) : e.finsuppEquivFunOnFinite_4.degree = d := by
  show ∑ i ∈ e.finsuppEquivFunOnFinite_4.support, e.finsuppEquivFunOnFinite_4 i = d
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)]
  exact e.2

theorem CorollariesLogCotangentCarrier_2.injectiveInProof_54 : Function.Injective (CorollariesLogCotangentCarrier_2.finsuppEquivFunOnFinite_4 (r := r) (d := d)) := by
  intro e e' h
  apply Subtype.ext
  funext l
  apply Fin.ext
  have := congrArg (fun f => f l) h
  simpa [CorollariesLogCotangentCarrier_2.finsuppEquivFunOnFinite_4] using this

theorem mvPolynomialIsHomogeneous_18 (w : CorollariesLogCotangentCarrier_2 r d → F) : (mvPolynomialInProof_32 w).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun e _ => isHomogeneous_monomial _ e.degreeEqD

theorem mvPolynomialLeLogHeight [NumberField F] (w : CorollariesLogCotangentCarrier_2 r d → F) :
    ∑ α ∈ (mvPolynomialInProof_32 w).support, logHeight₁ ((mvPolynomialInProof_32 w).coeff α) ≤ ∑ e, logHeight₁ (w e) := by
  classical
  have hnn : ∀ x : F, 0 ≤ logHeight₁ x := fun x => by
    rw [logHeight₁_eq_logHeight]
    exact logHeight_nonneg _
  have hinj := CorollariesLogCotangentCarrier_2.injectiveInProof_54 (r := r) (d := d)
  have hcoeff : ∀ e, (mvPolynomialInProof_32 w).coeff e.finsuppEquivFunOnFinite_4 = w e := by
    intro e
    simp only [mvPolynomialInProof_32, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single e (fun e' _ heImpl => if_neg (fun h => heImpl (hinj h))) (by simp)]
    simp
  have hsupp : (mvPolynomialInProof_32 w).support ⊆ Finset.univ.image (CorollariesLogCotangentCarrier_2.finsuppEquivFunOnFinite_4 (r := r) (d := d)) := by
    intro α hα
    by_contra hn
    apply (mem_support_iff.1 hα)
    simp only [mvPolynomialInProof_32, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun e _ => if_neg fun h => hn (Finset.mem_image.2 ⟨e, Finset.mem_univ _, h⟩)
  calc ∑ α ∈ (mvPolynomialInProof_32 w).support, logHeight₁ ((mvPolynomialInProof_32 w).coeff α)
      ≤ ∑ α ∈ Finset.univ.image (CorollariesLogCotangentCarrier_2.finsuppEquivFunOnFinite_4 (r := r) (d := d)),
          logHeight₁ ((mvPolynomialInProof_32 w).coeff α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ => hnn _
    _ = ∑ e, logHeight₁ (w e) := by
        rw [Finset.sum_image fun e _ e' _ h => hinj h]
        simp_rw [hcoeff]

end lawInProof_8


theorem homogeneousComponentEqMvPolynomial {K : Type} [Field K] {r : ℕ} (d : ℕ) (p : MvPolynomial (Fin (r + 1)) K) :
    homogeneousComponent d p = mvPolynomialInProof_32 fun e : CorollariesLogCotangentCarrier_2 r d => p.coeff e.finsuppEquivFunOnFinite_4 := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  simp only [mvPolynomialInProof_32, coeff_sum, coeff_monomial]
  split_ifs with hm
  · have hle : ∀ l, m l ≤ d := fun l => by
      rw [← hm]
      exact Finsupp.le_degree l m
    let e : CorollariesLogCotangentCarrier_2 r d := ⟨fun l => ⟨m l, Nat.lt_succ_of_le (hle l)⟩, by
      show ∑ l, m l = d
      rw [← Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => by simpa using hi)]
      exact hm⟩
    have he : e.finsuppEquivFunOnFinite_4 = m := by
      ext l
      rfl
    rw [Finset.sum_eq_single e (fun e' _ heImpl => if_neg fun h =>
      heImpl (CorollariesLogCotangentCarrier_2.injectiveInProof_54 (h.trans he.symm))) (by simp), if_pos he, he]
  · refine (Finset.sum_eq_zero fun e _ => if_neg fun h => hm ?_).symm
    rw [← h]
    exact e.degreeEqD

theorem homogeneousComponentIdentity_8 {K E : Type} [Field K] [Field E] {r : ℕ} (f : K →+* E) (d : ℕ)
    (p : MvPolynomial (Fin (r + 1)) K) : homogeneousComponent d (map f p) = map f (homogeneousComponent d p) := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

theorem iffKeySubmodule {K M N α γ : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (φ : M →ₗ[K] N) {u : γ → M} {v : α → M}
    (h : Submodule.span K (Set.range u) = Submodule.span K (Set.range v)) :
    (∀ c, φ (u c) = 0) ↔ ∀ a, φ (v a) = 0 := by
  have key : ∀ {β : Type} (x : β → M),
      (∀ c, φ (x c) = 0) ↔ Submodule.span K (Set.range x) ≤ LinearMap.ker φ :=
    fun x => by
      rw [Submodule.span_le, Set.range_subset_iff]
      rfl
  rw [key, key, h]

def mvPolynomialInProof_799 (K : Type) [Field K] (r d : ℕ) :
    (CorollariesLogCotangentCarrier_2 r d → K) →ₗ[K] MvPolynomial (Fin (r + 1)) K :=
  ∑ e, (monomial e.finsuppEquivFunOnFinite_4).comp (LinearMap.proj e)

theorem mvPolynomialIdentity_382 {K : Type} [Field K] {r d : ℕ} (u : CorollariesLogCotangentCarrier_2 r d → K) :
    mvPolynomialInProof_799 K r d u = mvPolynomialInProof_32 u := by
  simp [mvPolynomialInProof_799, mvPolynomialInProof_32]

theorem logHeightEqFinrank_10 {F F' K ι : Type} [Field F] [Field F'] [NumberField F'] [Field K] [NumberField K]
    [Algebra F F'] [Algebra F K] [Finite ι] (τ : F' →ₐ[F] K) (x : ι → F') :
    logHeight (fun i => τ (x i)) * finrank F F' = finrank F K * logHeight x := by
  letI : Algebra F' K := τ.toRingHom.toAlgebra
  haveI : IsScalarTower F F' K := IsScalarTower.of_algebraMap_eq fun a => (τ.commutes a).symm
  have h1 : logHeight (fun i => algebraMap F' K (x i)) = finrank F' K * logHeight x := heightEqFinrank x
  have h2 := Module.finrank_mul_finrank F F' K
  change logHeight (fun i => algebraMap F' K (x i)) * _ = _
  rw [h1, ← h2]
  push_cast
  ring

variable {g : ℕ} {k : Type} [Field k] {θ : k} {r : ℕ} {ι' : Type} [Fintype ι'] {n : ℕ}
  {σ : ι' → MvPolynomial (Fin (r + 1)) k}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}

theorem existsIsUnitEval {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) (arithmeticEffectiveForm_60 : Arithmetic.V.EffectiveForm.Bounded g μ)
    (hθ : aeval (fun _ => θ) μ = 0) (hσ : ∀ i, Sized g θ (σ i))
    (hPowEqMatrix : ∀ j l, ∃ q, Arithmetic.V.EffectiveForm.Bounded g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law j l)
    (F F' E : Type) [Field F] [NumberField F] [Algebra k F] [Field F'] [NumberField F'] [Field E] [Algebra k E]
    [Algebra F F'] [Algebra F E] [Algebra F' E] [IsScalarTower k F E] [IsScalarTower F F' E] [IsAlgClosure F E]
    (y : Fin (r + 1) → F') (b : Fin (r + 1)) (hb : y b = 1) (d : ℕ) :
    ∃ (s : ℕ) (w : Fin s → CorollariesLogCotangentCarrier_2 r d → F), s ≤ Fintype.card (CorollariesLogCotangentCarrier_2 r d) ∧
      (∀ x : Fin (r + 1) → E, (∀ i, ∑ e, algebraMap F E (w i e) * ∏ l, x l ^ (e.1 l : ℕ) = 0) ↔
        ∀ (f : F' →ₐ[F] E) i j,
          aeval x (homogeneousComponent d (mvPolynomialInProof_292 (σ i) (law j) fun l => f (y l))) = 0) ∧
      ∀ i e, logHeight₁ (w i e) ≤
        s * ((g ^ 2 + g) * logHeight y / finrank F F' + (g ^ 2 + g) * (g + 1) * finrank ℚ F) +
          s ^ 2 * finrank ℚ F := by
  classical
  letI : Algebra k F' := ((algebraMap F F').comp (algebraMap k F)).toAlgebra
  haveI : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let K : IntermediateField F E := IntermediateField.normalClosure F F' E
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  haveI : FiniteDimensional ℚ K := Module.Finite.trans F K
  haveI : NumberField K := ⟨⟩
  haveI : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k F E, IsScalarTower.algebraMap_apply k F K]
    rfl
  have hτ : ∀ f : F' →ₐ[F] E, ∃ τ : F' →ₐ[F] K, ∀ a, algebraMap K E (τ a) = f a := fun f =>
    ⟨f.codRestrict K.toSubalgebra (fun a => AlgHom.fieldRange_le_normalClosure f ⟨a, rfl⟩), fun a => rfl⟩
  let v : (F' →ₐ[F] K) × ι' × Fin n → CorollariesLogCotangentCarrier_2 r d → K :=
    fun a e => (mvPolynomialInProof_292 (σ a.2.1) (law a.2.2) fun l => a.1 (y l)).coeff e.finsuppEquivFunOnFinite_4
  have hvImpl : ∀ (τ : F' →ₐ[F] K) i j e,
      v (τ, i, j) e = τ ((mvPolynomialInProof_292 (σ i) (law j) y).coeff e.finsuppEquivFunOnFinite_4) := by
    intro τ i j e
    have := congrArg (fun q => q.coeff e.finsuppEquivFunOnFinite_4) (mvPolynomialIdentity_227 (τ.restrictScalars k) (σ i) (law j) y)
    rw [coeff_map] at this
    exact this.symm
  have matrixCondition_91 : ∀ (s : K ≃ₐ[F] K) a, ∃ a', ∀ e, s (v a e) = v a' e := by
    rintro s ⟨τ, i, j⟩
    refine ⟨((s : K →ₐ[F] K).comp τ, i, j), fun e => ?_⟩
    rw [hvImpl, hvImpl]
    rfl
  set H' : ℝ := (g ^ 2 + g) * logHeight y + (g ^ 2 + g) * (g + 1) * finrank ℚ F' with hHImpl
  have hD' : (0 : ℝ) < finrank F F' := by exact_mod_cast Module.finrank_pos
  have algebraMapInProof_152 : (0 : ℝ) < finrank F K := by exact_mod_cast Module.finrank_pos
  have hh : ∀ a, logHeight (v a) ≤ finrank F K * H' / finrank F F' := by
    rintro ⟨τ, i, j⟩
    have mulLeAdd := logHeightBound_57 hμ arithmeticEffectiveForm_60 hθ (hσ i) (hPowEqMatrix j) y b hb
      (fun e : CorollariesLogCotangentCarrier_2 r d => e.finsuppEquivFunOnFinite_4)
    have heq := logHeightEqFinrank_10 τ
      (fun e : CorollariesLogCotangentCarrier_2 r d => (mvPolynomialInProof_292 (σ i) (law j) y).coeff e.finsuppEquivFunOnFinite_4)
    have hfunImpl : v (τ, i, j) = fun e => τ ((mvPolynomialInProof_292 (σ i) (law j) y).coeff e.finsuppEquivFunOnFinite_4) := funext (hvImpl τ i j)
    rw [hfunImpl, le_div_iff₀ hD', heq]
    exact mul_le_mul_of_nonneg_left mulLeAdd (Nat.cast_nonneg _)
  obtain ⟨s, w, hs, hspanImpl, hw⟩ := cardEqSubmodule (F := F) (L := K) v matrixCondition_91 _ hh
  refine ⟨s, w, hs, fun x => ?_, fun i e => ?_⟩
  · let φ : (CorollariesLogCotangentCarrier_2 r d → K) →ₗ[K] E := (aeval x).toLinearMap.comp (mvPolynomialInProof_799 K r d)
    have hφ : ∀ u, φ u = aeval x (mvPolynomialInProof_32 u) := fun u => by
      simp [φ, mvPolynomialIdentity_382]
    have hvalImpl : ∀ (τ : F' →ₐ[F] K) i j, φ (v (τ, i, j)) =
        aeval x (homogeneousComponent d (mvPolynomialInProof_292 (σ i) (law j) fun l => algebraMap K E (τ (y l)))) := by
      intro τ i j
      have hm := mvPolynomialIdentity_227 (IsScalarTower.toAlgHom k K E) (σ i) (law j) (fun l => τ (y l))
      simp only [IsScalarTower.coe_toAlgHom, IsScalarTower.coe_toAlgHom'] at hm
      rw [hφ, ← hm, homogeneousComponentIdentity_8, aeval_map_algebraMap, homogeneousComponentEqMvPolynomial]
    have hleft : ∀ i, φ (fun e => algebraMap F K (w i e)) =
        ∑ e, algebraMap F E (w i e) * ∏ l, x l ^ (e.1 l : ℕ) := fun i => by
      rw [hφ, aevalEqAlgebraMap_28]
      simp only [← IsScalarTower.algebraMap_apply]
    simp_rw [← hleft]
    rw [iffKeySubmodule φ hspanImpl]
    constructor
    · intro h f i j
      obtain ⟨τ, hCardIdentity_10⟩ := hτ f
      have := h (τ, i, j)
      rw [hvalImpl] at this
      simpa only [hCardIdentity_10] using this
    · rintro h ⟨τ, i, j⟩
      rw [hvalImpl]
      exact h ((IsScalarTower.toAlgHom F K E).comp τ) i j
  · have hCoeffMembership : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ F K).symm
    have hFinrankIdentity_57 : (finrank ℚ F' : ℝ) = finrank ℚ F * finrank F F' := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ F F').symm
    have e1 : (s : ℝ) * (finrank F K * H' / finrank F F') + (s : ℝ) ^ 2 * finrank ℚ K =
        finrank F K * (s * ((g ^ 2 + g) * logHeight y / finrank F F' + (g ^ 2 + g) * (g + 1) * finrank ℚ F) +
          s ^ 2 * finrank ℚ F) := by
      rw [hCoeffMembership, hHImpl, hFinrankIdentity_57]
      field_simp
    exact le_of_mul_le_mul_left ((hw i e).trans_eq e1) algebraMapInProof_152

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_7
