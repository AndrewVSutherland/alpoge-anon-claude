import P.ShafarevichVarieties.NonIsotrivialFamilies.EuclideanSpaceDerivation
import P.ShafarevichVarieties.AlternantForms.InclusionSubalgebra

set_option autoImplicit false
namespace SmoothHypersurfaces
open IsSymmMatrixCondition MvPolynomial

theorem rangeCoeffMap : SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_3 → NormedAddCommGroupInnerProduct_6 → ValuationStrictCondition → NumberFieldMvPolynomialCondition_5 := by
  intro el constantCoeffEqAdd gb lb n d r p c θ k E _ _ _ _ F₀ hθ hd hF hs
  obtain ⟨ε⟩ := el n d
  obtain ⟨l, hl⟩ := ε.ne E F₀ (IsSymmMatrixCondition.lamNeZero (k := k) hd) hF hs
  refine ⟨(Set.range fun α => F₀.coeff α) ∪ ⋃ i, ⋃ j, Set.range fun α =>
    (C (val F₀ (ε.φ l))⁻¹ * map (val F₀) (ε.G l i j)).coeff α,
    (subringGtCoeff _).union (Set.finite_iUnion fun i => Set.finite_iUnion fun j => subringGtCoeff _), ?_⟩
  rintro A' A e D δ M F ⟨fg, eA, e0, hT, hD⟩ le hi logHeightInProof_9 hM
  obtain ⟨G, H, hG, cG, hH⟩ := chartImpl A' ⟨e, eA⟩ _ ε.N d F₀ _ hl hF (ε.cert E F₀ hF l) (fun α => hT _ (Or.inl ⟨α, rfl⟩))
    fun i j α => hT _ (Or.inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, α, rfl⟩⟩))
  obtain ⟨q, y, y0Impl, hy⟩ := rangeEqTop A' fg
  have cF : ∀ α, F₀.coeff α = ((F.coeff α : A) : E) := fun α => by rw [← logHeightInProof_9, coeff_map]; rfl
  choose a B hB using fun b => lb n d r c θ k A' _ y (finrankBound A' (D b) (hD b).1) ⟨e, eA⟩ ⟨_, (hD b).2⟩ G hθ hy
    (Subtype.ext (mul_div_cancel₀ (D b e) e0).symm) hG
    fun φ he K _ ψ x _ hx => mvPolynomialEqZero_3 (φ : A' →+* ℂ) ψ _ ε.N G H he hH x hx
  refine ⟨q + 1, fun i => Subalgebra.inclusion le (y i ^ ((∑ b, a b) * p)), p.factorial * (∑ b, |B b|) ^ (2 * p),
    fun i => (y i ^ ((∑ b, a b) * p)).2, fun φ => ?_⟩
  have he := mvPolynomialIdentity A' A le φ ⟨e, eA⟩ e0 hi
  have h1 : map (φ : A →+* ℂ) F = C (φ.comp (Subalgebra.inclusion le) ⟨e, eA⟩)⁻¹ *
      map (φ.comp (Subalgebra.inclusion le) : A' →+* ℂ) G := by
    ext α
    rw [coeff_C_mul, coeff_map, coeff_map]
    exact valueImpl A' A le φ _ _ _ he ((cG α).trans (congrArg _ (cF α)))
  have h2 : ∀ b, ∑ a, φ (M b a) • map (φ : A →+* ℂ) (coeffIdentity_6 (δ a) F) = C (φ.comp (Subalgebra.inclusion le) ⟨e, eA⟩)⁻¹ *
      map (φ.comp (Subalgebra.inclusion le) : A' →+* ℂ) (coeffIdentity_6 (finrankBound A' (D b) (hD b).1) G - C ⟨_, (hD b).2⟩ * G) := by
    intro b
    ext α
    have h3 : (∑ a, φ (M b a) • map (φ : A →+* ℂ) (coeffIdentity_6 (δ a) F)).coeff α = φ (∑ a, M b a * δ a (F.coeff α)) := by
      rw [coeff_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [coeff_smul, coeff_map, ((constantCoeffEqAdd n A F).2.2.2.2.2.2.2.2.2 k (δ a)).1, map_mul, smul_eq_mul]
      rfl
    rw [h3, coeff_C_mul, coeff_map, coeff_sub, coeff_C_mul, ((constantCoeffEqAdd n A' G).2.2.2.2.2.2.2.2.2 k _).1]
    refine valueImpl A' A le φ _ _ _ he ?_
    have h4 : ((∑ a, M b a * δ a (F.coeff α) : A) : E) = D b (F.coeff α : A) := by
      rw [hM b]; push_cast; rfl
    rw [h4, ← field (D b) e _ e0, ← cF]
    exact (congrArg (fun t : E => D b t - D b e / e * t) (cG α) :)
  have h5 := (gb p _ fun a => θ (map (φ : A →+* ℂ) F) (map (φ : A →+* ℂ) (coeffIdentity_6 (δ a) F))).2.2.1 (M.map φ)
  have h6Impl : φ M.det = (M.map φ).det := φ.map_det M
  rw [maxLeRange, mul_comm, h6Impl, ← h5]
  have h7 := bound a B (fun i => φ.comp (Subalgebra.inclusion le) (y i)) (by rw [y0Impl, map_one]) _ _
    (fun R hR hy b => hB b _ R he hR hy) (gb p _ _).2.2.2
  simp only [← map_pow] at h7
  refine le_trans (le_of_eq (congrArg matrixGram (funext fun b => ?_))) h7
  rw [← h2, ← h1, map_sum]
  exact Finset.sum_congr rfl fun a _ => (map_smul _ _ _).symm

end SmoothHypersurfaces
