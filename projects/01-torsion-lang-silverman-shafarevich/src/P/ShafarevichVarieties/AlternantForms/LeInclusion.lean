import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.AlternantForms.Lift
import P.ShafarevichVarieties.AlternantForms.SubalgebraPowMem
import P.ShafarevichVarieties.AlternantForms.InclusionSubalgebra

set_option autoImplicit false
namespace ProjectiveVarieties.FlowCompHasFDerivAtTheory
open Filter Topology Metric MvPolynomial SmoothHypersurfaces

theorem supportEqUpdate {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ} (D : Derivation k A A) (F : MvPolynomial (Fin n) A) (α) :
    (coeffIdentity_6 D F).coeff α = D (F.coeff α) := by
  rw [coeffIdentity_6, coeff_sum, Finset.sum_eq_single α (fun β _ h => by rw [coeff_monomial, if_neg h])
    (fun h => by rw [coeff_monomial, if_pos rfl, notMem_support_iff.1 h, map_zero]), coeff_monomial, if_pos rfl]

theorem coeffIdentity_347 {k A J : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {N p : ℕ} (δ : Fin p → Derivation k A A)
    (G : J → AddSubmonoidSubmoduleCarrier N A) (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ) (j α) : (differentiableOnGtFderiv δ G φ v j).coeff α = ∑ a, v a * φ (δ a ((G j).coeff α)) := by
  rw [differentiableOnGtFderiv, Finset.sum_apply, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, coeff_smul, toAffinePoint, coeff_map, supportEqUpdate, smul_eq_mul]
  rfl

theorem bound (fl : SmoothHypersurfaces.PairSpaceCondition) (co : ArithmeticAbelianHeightsCondition_5) (equivPerm : ProjectiveVarieties.AddSubmonoidEuclideanSpaceCondition_2) {N n d : ℕ} {J : Type} [Fintype J] {c : ℝ} {θ : AddSubmonoidIsFormCondition N J} {k A' A ι : Type}
    [Field k] [Algebra k ℂ] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] [Algebra A' A] [IsScalarTower k A' A] [Finite ι]
    (y : ι → A') (e u : A') [IsLocalization.Away e A] (D' : Derivation k A' A') (D : Derivation k A A) (G : J → AddSubmonoidSubmoduleCarrier N A)
    (m : PosContContinuousOnAnalyticOnNhdData n d 0 0 c θ) (hy : Algebra.adjoin k (Set.range y) = ⊤) (he : D' e = e * u)
    (hD : ∀ x, D (algebraMap A' A x) = algebraMap A' A (D' x)) (hF : IsHomogeneousGenCondition n d 0 0 G) :
    ∃ (r : ℕ) (B : ℝ), ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖φ (algebraMap A' A (y i))‖ ≤ R) →
      ‖θ (toAffinePoint (φ : A →+* ℂ) G) (differentiableOnGtFderiv (fun _ : Fin 1 => D) G φ fun _ => 1)‖ ≤ B * R ^ r := by
  obtain ⟨r, B, constantZeroImpl, h⟩ := fl k A' ι y D' hy
  refine ⟨r, √(2 / c) * B, fun φ R R1Impl hR => ?_⟩
  obtain ⟨Φ, h0, h1⟩ := h (φ.comp (IsScalarTower.toAlgHom k A' A)) R R1Impl hR
  obtain ⟨Ψ, rfl, h2⟩ := IsSymmMatrixCondition.lift e hD φ Φ isOpen_ball (fun s hs => ⟨(h1 s hs).1, (h1 s hs).2 e u he
    ((IsLocalization.Away.algebraMap_isUnit e).map φ).ne_zero⟩) fun a => by rw [h0]; rfl
  have p : 0 < B * R ^ r := by positivity
  obtain ⟨-, evalEqZero_3, matrixInProof_91⟩ := (co 1 k A J J (ball 0 (B * R ^ r)⁻¹) (fun z => Ψ (z 0)) isOpen_ball fun x z hz =>
    AnalyticAt.comp (g := fun t => Ψ t x) (f := fun z : Fin 1 → ℂ => z 0) (DifferentiableOn.analyticOnNhd (fun t ht => (h2 t ht x).differentiableAt.differentiableWithinAt)
      isOpen_ball _ (mem_ball_zero_iff.2 ((norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.1 hz)))) ((ContinuousLinearMap.proj (R := ℂ) 0).analyticAt z)).1
    N n d 0 0 G hF
  have := equivPerm N n d 0 0 _ c _ θ _ m (inv_pos.2 p) evalEqZero_3
  rw [polynomialMvPolynomial, matrixInProof_91 1 (fun _ => D) (fun _ => 1) 0 _ fun x => by
    have := ((h2 0 (mem_ball_self (inv_pos.2 p)) x).comp_hasFDerivAt (0 : Fin 1 → ℂ) (hasFDerivAt_apply (𝕜 := ℂ) 0 0)).fderiv
    rw [Function.comp_def] at this
    simp [this], inv_pow, div_inv_eq_mul] at this
  have c0 := m.pos
  rw [mul_assoc]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀' c0]
  exact this

theorem sq0Impl {p q : ℕ} (a : Fin p → ℕ) (B : Fin p → ℝ) (y : Fin (q + 1) → ℂ) (y0Impl : y 0 = 1) (b : Fin p) (v : ℝ) (v0 : 0 ≤ v)
    (hvImpl : ∀ R : ℝ, 1 ≤ R → (∀ i, ‖y i‖ ≤ R) → v ≤ B b * R ^ a b) : v ^ 2 ≤ (∑ b, |B b|) ^ 2 * ∑ i, ‖y i ^ (∑ b, a b)‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖y i‖
  have R1Impl : 1 ≤ ‖y i‖ := by simpa [y0Impl] using hi 0
  have constantZeroImpl : 0 ≤ ∑ b, |B b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have : v ≤ (∑ b, |B b|) * ‖y i‖ ^ ∑ b, a b := (hvImpl _ R1Impl hi).trans
    (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun b => |B b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b))) (pow_le_pow_right₀ R1Impl (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)))
      (by positivity) constantZeroImpl)
  refine (pow_le_pow_left₀ v0 this 2).trans ?_
  rw [mul_pow, ← norm_pow]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => ‖y i ^ (∑ b, a b)‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ i)) (by positivity)

theorem sNeMass {k A' A : Type} [Field k] [Algebra k ℂ] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] {p q : ℕ} (a : Fin p → ℕ)
    (B : Fin p → ℝ) (i : A' →ₐ[k] A) (φ : A →ₐ[k] ℂ) (y : Fin (q + 1) → A') (y0Impl : y 0 = 1) (b : Fin p) (v : ℝ)
    (hvImpl : ∀ R : ℝ, 1 ≤ R → (∀ t, ‖φ (i (y t))‖ ≤ R) → v ≤ B b * R ^ a b) (v0 : 0 ≤ v) :
    v ^ 2 ≤ (∑ b, |B b|) ^ 2 * ∑ t, ‖φ (i (y t ^ ∑ b, a b))‖ ^ 2 := by
  simp only [map_pow]
  exact sq0Impl a B (fun t => φ (i (y t))) (by rw [y0Impl, map_one, map_one]) b v v0 hvImpl

theorem algebraicIndependentEqZero {k A' A J : Type} [Field k] [Algebra k ℂ] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] {N p : ℕ} (θ : AddSubmonoidIsFormCondition N J)
    (i : A' →ₐ[k] A) (G : J → AddSubmonoidSubmoduleCarrier N A') (F : J → AddSubmonoidSubmoduleCarrier N A) (h : ∀ j α, i ((G j).coeff α) = (F j).coeff α) (D : Derivation k A' A')
    (δ : Fin p → Derivation k A A) (v : Fin p → A) (hD : ∀ x, i (D x) = ∑ a, v a * δ a (i x)) (φ : A →ₐ[k] ℂ) :
    ‖θ (toAffinePoint (φ.comp i : A' →+* ℂ) G) (differentiableOnGtFderiv (fun _ : Fin 1 => D) G (φ.comp i) fun _ => 1)‖ =
      ‖θ (toAffinePoint (φ : A →+* ℂ) F) (differentiableOnGtFderiv δ F φ fun a => φ (v a))‖ := by
  have h1 : toAffinePoint (φ.comp i : A' →+* ℂ) G = toAffinePoint (φ : A →+* ℂ) F :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [toAffinePoint, toAffinePoint, coeff_map, coeff_map, ← h]
      rfl
  have h2 : (differentiableOnGtFderiv (fun _ : Fin 1 => D) G (φ.comp i) fun _ => 1) = differentiableOnGtFderiv δ F φ fun a => φ (v a) :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [coeffIdentity_347, coeffIdentity_347, Fin.sum_univ_one, one_mul, AlgHom.comp_apply, hD, h, map_sum]
      exact Finset.sum_congr rfl fun a _ => map_mul φ _ _
  rw [h1, h2]
end ProjectiveVarieties.FlowCompHasFDerivAtTheory

namespace ProjectiveVarieties
open SmoothHypersurfaces.IsSymmMatrixCondition MvPolynomial

theorem finRangeMap : CramerGeneratesSolutionsGlobalData → ArithmeticAbelianHeightsCondition_5 → SubalgebraDerivationCondition_2 := by
  intro o co N n d p J _ c θ k E _ _ _ _ G₀ hθ hF
  obtain ⟨T, fin, hT⟩ := o.hMap_13 N n d 0 0 E _ _ hF
  refine ⟨(⋃ j, Set.range fun α => (G₀ j).coeff α) ∪ T, (Set.finite_iUnion fun j => subringGtCoeff _).union fin, ?_⟩
  rintro A' A e D δ M F ⟨fg, eA, e0, hA, hD⟩ le hi logHeightInProof_9 hM
  have mem : ∀ t, e * t ∈ A' → t ∈ LieSubmoduleSubmoduleCondition_5.localizationAwayMap A' eA := fun t h => ⟨1, by rwa [pow_one]⟩
  choose G hG using fun j => transitionMapImpl (LieSubmoduleSubmoduleCondition_5.localizationAwayMap A' eA) (G₀ j) fun α => mem _ (hA _ (Or.inl (Set.mem_iUnion.2 ⟨j, α, rfl⟩)))
  have cG : ∀ j α, (G₀ j).coeff α = (((G j).coeff α : LieSubmoduleSubmoduleCondition_5.localizationAwayMap A' eA) : E) := fun j α => by rw [← hG, coeff_map]; rfl
  have cF : ∀ j α, (G₀ j).coeff α = (((F j).coeff α : A) : E) := fun j α => by rw [← logHeightInProof_9, toAffinePoint, coeff_map]; rfl
  have evalEqZero_3 := hT (LieSubmoduleSubmoduleCondition_5.localizationAwayMap A' eA) (LieSubmoduleSubmoduleCondition_5.localizationAwayMap A' eA).val.toRingHom G Subtype.val_injective (fun t ht => ⟨⟨t, mem _ (hA _ (Or.inr ht))⟩, rfl⟩)
    (_root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [toAffinePoint, coeff_map, cG]; rfl)
  obtain ⟨q, y, y0Impl, hy⟩ := rangeEqTop A' fg
  let _ := (Subalgebra.inclusion (LieSubmoduleSubmoduleCondition_5.le A' eA)).toRingHom.toAlgebra
  have : IsScalarTower k A' (LieSubmoduleSubmoduleCondition_5.localizationAwayMap A' eA) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := LieSubmoduleSubmoduleCondition_5.detLog A' eA e0
  choose m B hB using fun j => FlowCompHasFDerivAtTheory.bound o.flow co o.normLePow_2 (A := LieSubmoduleSubmoduleCondition_5.localizationAwayMap A' eA) y ⟨e, eA⟩ ⟨_, (hD j).2⟩ (finrankBound A' (D j) (hD j).1)
    (finrankBound _ (D j) (LieSubmoduleSubmoduleCondition_5.intermediateFieldAlgebraicNumbers A' eA e0 _ (hD j).1 (hD j).2)) G hθ hy (Subtype.ext (mul_div_cancel₀ (D j e) e0).symm) (fun _ => rfl) evalEqZero_3
  refine ⟨q + 1, fun i => Subalgebra.inclusion le (y i ^ (∑ j, m j)), (∑ j, |B j|) ^ 2, fun i => (y i ^ (∑ j, m j)).2, fun φ b => ?_⟩
  have le' := LieSubmoduleSubmoduleCondition_5.oneLeFinrank A' eA le e0 hi
  have h1 := FlowCompHasFDerivAtTheory.algebraicIndependentEqZero θ (Subalgebra.inclusion le') G F (fun β α => Subtype.ext ((cG β α).symm.trans (cF β α)))
    (finrankBound _ (D b) (LieSubmoduleSubmoduleCondition_5.intermediateFieldAlgebraicNumbers A' eA e0 _ (hD b).1 (hD b).2)) δ (M b) (fun x => Subtype.ext (by
      refine (hM b (Subalgebra.inclusion le' x)).trans ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl)) φ
  exact FlowCompHasFDerivAtTheory.sNeMass m B (Subalgebra.inclusion le) φ y y0Impl b _
    (fun R hR hy => h1.ge.trans (hB b (φ.comp (Subalgebra.inclusion le')) R hR hy)) (norm_nonneg _)

end ProjectiveVarieties
