import P.SpecialClosureComplexity.AdicCongruenceSubgroups.FactorizationGeneralLinearGroup
import P.SpecialClosureComplexity.HilbertFunctionBounds.ConstantZeroNumberField
import P.PureShimuraVarieties.AdelicGaloisAction.IsAlgebraicFinrankBoundMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.TendstoImplicitFunctionOfProdTheory
open E (snocLast)
open scoped IntermediateField
variable {F L : snocLast} {σ τ : ℂ ≃+* ℂ} {z θ : ℂ}

theorem zMemF [FiniteDimensional ℚ F] (h : ∀ σ : ℂ ≃+* ℂ, ValuationAlgebraMapCondition F σ (.refl ℂ) → σ z = z) : z ∈ F := by
  have : NumberField F := ⟨⟩
  have c : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have a : IsAlgebraic F z := (SiegelModularVarieties.F.isAlgebraicFinrankBoundMap SiegelModularVarieties.F.cardinalInProof F.toSubfield c).2.1 z
    ((Set.countable_singleton z).mono fun _ ⟨σ, s, e⟩ => e.trans (h σ s))
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  have := NumberField.of_module_finite F F⟮z⟯
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 (IntermediateField.finrank_adjoin_simple_eq_one_iff.1 (by
    rw [← AlgHom.card F F⟮z⟯ ℂ]
    refine Fintype.card_eq_one_iff.2 ⟨F⟮z⟯.val, fun φ => IntermediateField.adjoin_algHom_ext F ?_⟩
    rintro _ rfl
    obtain ⟨s, hs⟩ := SpecialClosureComplexity.expAevalIdentity.existsCountableFinBasis F⟮_⟯.val.toRingHom φ.toRingHom
    exact (hs _).symm.trans (h s fun x m => (hs (algebraMap F _ ⟨x, m⟩)).trans (φ.commutes _))) : z ∈ (⊥ : IntermediateField F ℂ))
  exact y.2
theorem supLeRingHom (a : ValuationAlgebraMapCondition L σ τ) (b : ValuationAlgebraMapCondition F σ τ) : ValuationAlgebraMapCondition (L ⊔ F) σ τ :=
  sup_le (c := (RingHom.eqLocusField σ.toRingHom τ.toRingHom).toIntermediateField fun x =>
    (map_ratCast σ x).trans (map_ratCast τ x).symm) a b
theorem supLeComapMem (a : ∀ z ∈ L, σ z ∈ L) (b : ∀ z ∈ F, σ z ∈ F) : ∀ z ∈ L ⊔ F, σ z ∈ L ⊔ F :=
  sup_le (c := (L ⊔ F).comap σ.toRingHom.toRatAlgHom) (fun z m => (le_sup_left : L ≤ _) (a z m))
    fun z m => (le_sup_right : F ≤ _) (b z m)
theorem reflInProof_7 (c : Lie.FiniteDimensionalStarCondition L) (r : ∀ z ∈ L, star z = z → z ∈ F) (m : θ ∈ L) (valueNeZero_6 : θ ≠ 0) (st : star θ = -θ)
    (elimMono : ValuationAlgebraMapCondition F σ (.refl ℂ)) (k : σ θ = θ) : ValuationAlgebraMapCondition L σ (.refl ℂ) := fun z hz => by
  have subringInProof_19 : star z ∈ L := (c.2.2 starRingAut z hz).1
  have h1 : σ (z + star z) = z + star z := elimMono _ (r _ (add_mem hz subringInProof_19) (by rw [star_add, star_star, add_comm]))
  have h2 : σ ((z - star z) * θ) = (z - star z) * θ := elimMono _ (r _ (mul_mem (sub_mem hz subringInProof_19) m) (by
    rw [star_mul', st, star_sub, star_star]; ring))
  rw [map_mul, k, mul_left_inj' valueNeZero_6, map_sub] at h2
  rw [map_add] at h1
  show σ z = z
  linear_combination (h1 + h2) / 2
theorem zMemF_2 (c : Lie.FiniteDimensionalStarCondition L) (t : subringInProof_7 F) (r : ∀ z ∈ L, star z = z → z ∈ F) (m : z ∈ L ⊔ F) (e : star z = z) : z ∈ F := by
  have := t.1
  obtain ⟨a, ha, a0⟩ := c.2.1
  have m' := sub_mem ha (c.2.2 starRingAut a ha).1
  change a - star a ∈ L at m'
  have st : star (a - star a) = -(a - star a) := by rw [star_sub, star_star, neg_sub]
  have valueNeZero_6 : a - star a ≠ 0 := fun h => a0 (Complex.conj_eq_iff_im.1 (sub_eq_zero.1 h).symm)
  refine zMemF fun σ elimMono => ?_
  have k : σ (_ * _) = _ * _ := elimMono _ (r _ (mul_mem m' m') (by rw [star_mul', st, neg_mul_neg]))
  rw [map_mul] at k
  rcases mul_self_eq_mul_self_iff.1 k with k | k
  · exact supLeRingHom (reflInProof_7 c r m' valueNeZero_6 st elimMono k) elimMono z m
  have hStarRingAutEqStar : ValuationAlgebraMapCondition F (σ.trans starRingAut) (.refl ℂ) := fun x hx => (congrArg star (elimMono x hx)).trans (t.2 x hx σ).2
  have : star (σ z) = z := supLeRingHom (reflInProof_7 c r m' valueNeZero_6 st hStarRingAutEqStar ((congrArg star k).trans (by rw [star_neg, st, neg_neg]))) hStarRingAutEqStar z m
  exact (star_star _).symm.trans ((congrArg star this).trans e)
theorem lieInProof_20 (c : Lie.FiniteDimensionalStarCondition L) (t : subringInProof_7 F) : Lie.FiniteDimensionalStarCondition (L ⊔ F) :=
  have := c.1
  have := t.1
  ⟨inferInstance, let ⟨a, m, h⟩ := c.2.1; ⟨a, (le_sup_left : L ≤ _) m, h⟩, fun σ z m =>
    ⟨supLeComapMem (fun z m => (c.2.2 σ z m).1) (fun z m => (t.2 z m σ).1) z m,
      supLeRingHom (σ := starRingAut.trans σ) (τ := σ.trans starRingAut) (fun z m => (c.2.2 σ z m).2)
        (fun z m => (congrArg σ (t.2 z m σ).2).trans (t.2 _ (t.2 z m σ).1 σ).2.symm) z m⟩⟩

end PureShimura.AdicIndexBounds.TendstoImplicitFunctionOfProdTheory
