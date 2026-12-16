import P.FunctionFieldValuations.LaurentExpansions.Points

noncomputable section
namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V Module IntermediateField Polynomial WithZero SmoothCurve SubringMapsCondition MilnorWood
open scoped Classical LaurentSeries

namespace LeadingCoeffOfSingleLeadingCoeffTheory

theorem iffIff_11 {k M : Type} [Field k] [Field M] [Algebra k M] (j : M →ₐ[k] k⸨X⸩) (a : k⸨X⸩) :
    a ∈ regularOff j ↔ ∃ f, Field.ValuationSubringAlgebraMapCondition j f ∧ j f = a := by
  refine ⟨fun h => ?_, fun ⟨f, h, e⟩ => Algebra.subset_adjoin ⟨f, h, e⟩⟩
  replace h : a ∈ Algebra.adjoin k (j '' {f | Field.ValuationSubringAlgebraMapCondition j f}) := h
  induction h using Algebra.adjoin_induction with
  | mem _ h => exact h
  | algebraMap c => exact ⟨_, fun _ h _ => h c, j.commutes c⟩
  | add _ _ _ _ h h' =>
    obtain ⟨f, h, rfl⟩ := h
    obtain ⟨g, h', rfl⟩ := h'
    exact ⟨f + g, fun W a b => add_mem (h W a b) (h' W a b), map_add _ _ _⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨f, h, rfl⟩ := h
    obtain ⟨g, h', rfl⟩ := h'
    exact ⟨f * g, fun W a b => mul_mem (h W a b) (h' W a b), map_mul _ _ _⟩

def prodIdentity_3 (k : Type) [Field k] : k⸨X⸩ →*₀ k where
  toFun := HahnSeries.leadingCoeff
  map_zero' := HahnSeries.leadingCoeff_zero
  map_one' := HahnSeries.leadingCoeff_one
  map_mul' x y := HahnSeries.leadingCoeff_mul x y

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : valuationSubringInProof K L} {J : L →ₐ[K] K⸨X⸩}

theorem orderIdentity_6 (h : ∀ f, x.1 f ≤ 1 ↔ 0 ≤ (J f).order) {τ : L} (hτ : (J τ).order = 1) (z : L) :
    (J z).order = x.valuationIdentity z := by
  have t0 : τ ≠ 0 := fun e => by simp [e] at hτ
  have ne : ∀ {z : L}, z ≠ 0 → J z ≠ 0 := fun e => (map_ne_zero J).2 e
  have finrankEqSubmodule : ∀ n : ℤ, (J (τ ^ n)).order = n := fun n => by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · simp [HahnSeries.order_pow, hτ]
    · rw [zpow_neg, map_inv₀, hahnSeries.orderIdentity_9 (ne (zpow_ne_zero _ t0))]
      simp [HahnSeries.order_pow, hτ]
  have one : ∀ z ≠ 0, (J z).order = 0 → x.valuationIdentity z = 0 := fun z z0 e => by
    have a := (x.vAddIffValuation z).2 ((h z).2 e.ge)
    have b := (x.vAddIffValuation z⁻¹).2 ((h _).2 (by rw [map_inv₀, hahnSeries.orderIdentity_9 (ne z0), e, neg_zero]))
    rw [← zpow_neg_one, x.valuationIdentityIdentity] at b
    omega
  have key : ∀ z ≠ 0, x.valuationIdentity z = (J z).order * x.valuationIdentity τ := fun z z0 => by
    have p := zpow_ne_zero (-(J z).order) t0
    have := one _ (mul_ne_zero z0 p) (by rw [map_mul, HahnSeries.order_mul (ne z0) (ne p), finrankEqSubmodule, add_neg_cancel])
    rw [x.orderIdentity_2 z0 p, x.valuationIdentityIdentity] at this
    linarith
  have e := key _ x.withZeroIdentity.2.2
  rw [x.withZeroIdentity.2.1] at e
  have e' := Int.eq_one_of_mul_eq_one_left ((x.vAddIffValuation τ).2 ((h τ).2 (by omega))) e.symm
  rcases eq_or_ne z 0 with rfl | z0
  · simp [valuationSubringInProof.valuationIdentity]
  · rw [key z z0, e', mul_one]

theorem optionEquivLeftEqAeval (h : ∀ z, (J z).order = x.valuationIdentity z) {z : L} (hz : x.valuationIdentity z = 0) : x.ev z = prodIdentity_3 K (J z) := by
  refine x.optionEquivLeftEqAeval ?_
  set w := z - algebraMap K L (prodIdentity_3 K (J z)) with hw
  rcases eq_or_ne w 0 with e | finsuppStrictBound
  · simp [e]
  rw [← x.valuationIdentityPos finsuppStrictBound, ← h]
  by_contra! c
  refine hahnSeries.coeffNeZero_6 ((map_ne_zero J).2 finsuppStrictBound) ?_
  generalize (J w).order = n at c
  rw [hw, map_sub, J.commutes, hahnSeries.algebraMapEqHahnSeries_8 K K, HahnSeries.coeff_sub, HahnSeries.C_apply]
  rcases c.eq_or_lt with rfl | c
  · rw [HahnSeries.coeff_single_same, sub_eq_zero]
    change _ = (J z).leadingCoeff
    rw [HahnSeries.leadingCoeff_eq, h, hz]
  · rw [HahnSeries.coeff_single_of_ne c.ne, sub_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rwa [h, hz])

theorem withZeroIdentity_6 : ∃ τ, x.valuationIdentity τ = 1 ∧ prodIdentity_3 K (J τ) = 1 := by
  have c : prodIdentity_3 K (J x.u) ≠ 0 := (_root_.map_ne_zero _).2 ((map_ne_zero J).2 x.withZeroIdentity.2.2)
  refine ⟨algebraMap K L (prodIdentity_3 K (J x.u))⁻¹ * x.u, ?_, ?_⟩
  · rw [x.orderIdentity_2 (by simpa using x.withZeroIdentity.2.2) x.withZeroIdentity.2.2, x.algebraMapEqZero, x.withZeroIdentity.2.1, zero_add]
  · rw [map_mul, map_mul, J.commutes, hahnSeries.algebraMapEqHahnSeries_8 K K]
    change HahnSeries.leadingCoeff _ * _ = _
    rw [HahnSeries.C_apply, HahnSeries.leadingCoeff_of_single]
    exact inv_mul_cancel₀ c

theorem iffElimCondition [IsAlgClosed K] [submoduleInProof_4 K L] (h : ∀ z, (J z).order = x.valuationIdentity z) (z : L) :
    Field.ValuationSubringAlgebraMapCondition J z ↔ ∀ P ≠ x, P.1 z ≤ 1 := by
  refine ⟨fun H P hP => ?_, fun H W hW ⟨y, hy, hy'⟩ => ?_⟩
  · obtain ⟨w, a, b⟩ := oneStrictBound_29 hP.symm
    refine H P.1.valuationSubring (algebraMapLeOne P) ⟨w, b.le, ?_⟩
    rw [h, ← not_le, x.vAddIffValuation, not_le]
    exact a
  · rcases eq_or_ne W ⊤ with rfl | t
    · trivial
    obtain ⟨P, hP⟩ := coeffIdentity_11 W t hW
    refine (hP z).2 (H P ?_)
    rintro rfl
    rw [h, ← not_le, P.vAddIffValuation] at hy'
    exact hy' ((hP y).1 hy)

theorem existsHASubalgebra [IsAlgClosed K] [submoduleInProof_4 K L] {F : Type} [Field F] [Algebra F K] (A : Subalgebra F F⸨X⸩)
    [Algebra.FiniteType F A] (ψ : A →+* L) (h : ∀ z, (J z).order = x.valuationIdentity z)
    (hψ : ∀ a, J (ψ a) = hahnSeries.toFunAlgebraMap_3 F K a) (hA : regularOff J = extend A K) :
    ∃ τ, SignTypeCondition_2 A ψ x τ := by
  obtain ⟨τ, h1, h2⟩ := withZeroIdentity_6 (x := x) (J := J)
  have t0 : τ ≠ 0 := fun e => by simp [e] at h2
  have hA' : regularOff J = (Algebra.adjoin K (Set.range ψ)).map J := by
    rw [hA, AlgHom.map_adjoin]
    change Algebra.adjoin K ((fun y : F⸨X⸩ => y.map (algebraMap F K)) '' A) = _
    congr 1
    ext s
    exact ⟨fun ⟨a, b, e⟩ => ⟨_, ⟨⟨a, b⟩, rfl⟩, (hψ _).trans e⟩, fun ⟨_, ⟨a, rfl⟩, e⟩ => ⟨a, a.2, (hψ a).symm.trans e⟩⟩
  have hm : ∀ z, z ∈ Algebra.adjoin K (Set.range ψ) ↔ ∀ P ≠ x, P.1 z ≤ 1 := fun z => by
    rw [← iffElimCondition h]
    refine ⟨fun H => ?_, fun H => ?_⟩
    · obtain ⟨f, a, e⟩ := (iffIff_11 J (J z)).1 (hA' ▸ ⟨z, H, rfl⟩)
      exact J.injective e ▸ a
    · obtain ⟨f, a, e⟩ : J z ∈ (Algebra.adjoin K (Set.range ψ)).map J := hA' ▸ (iffIff_11 J (J z)).2 ⟨z, H, rfl⟩
      exact J.injective e ▸ a
  have o : ∀ a, x.valuationIdentity (ψ a) = a.1.order := fun a => by rw [← h, hψ, hahnSeries.orderIdentity_16]
  refine ⟨τ, fun c => J.injective ?_, ‹_›, h1, fun a => ⟨o a, ?_⟩,
    fun a => (hm _).1 (Algebra.subset_adjoin ⟨a, rfl⟩), fun k z hz => ?_⟩
  · change J _ = J _
    rw [hψ, J.commutes, Subalgebra.coe_algebraMap, AlgHom.commutes, hahnSeries.algebraMapEqHahnSeries_8 K K,
      hahnSeries.algebraMapEqHahnSeries_8 F K]
    rfl
  · rw [optionEquivLeftEqAeval h, map_div₀, map_div₀, map_zpow₀, map_zpow₀, h2, one_zpow, div_one, hψ]
    · change (hahnSeries.toFunAlgebraMap_3 F K a).leadingCoeff = _
      rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hahnSeries.orderIdentity_16]
      rfl
    · rcases eq_or_ne (ψ a) 0 with e | e
      · simp [e, valuationSubringInProof.valuationIdentity]
      · rw [div_eq_mul_inv, ← zpow_neg, x.orderIdentity_2 e (zpow_ne_zero _ t0), x.valuationIdentityIdentity, o, h1]
        ring
  · have : z ∈ (Algebra.adjoin K (Set.range ψ)).toSubmodule := (hm z).2 fun P hP => by
      simpa [hP] using withZeroIff.1 hz P
    rw [Algebra.adjoin_eq_span] at this
    refine Submodule.span_mono ?_ this
    exact (Submonoid.closure_le (S := ψ.range.toSubmonoid)).2 subset_rfl

end LeadingCoeffOfSingleLeadingCoeffTheory
open LeadingCoeffOfSingleLeadingCoeffTheory

theorem fieldToAlgebra_3 (_h : ValuationSubringData_15) : LaurentExpansions.PairValuationSubringCondition_3 := by
  intro K L _ _ _ _ _ _ F _ _ _ _ P ι m x y j I G hj hI
  let _ : Algebra P.C.field L := ι.toAlgebra
  let _ : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F P.C.field L := .of_algebraMap_eq fun c => (G.const c).symm
  obtain ⟨J, h1, h2, h3⟩ := hahnSeries compactnessRegSpecialise (isPushoutLeAntisymm compactnessRegSpecialise) F P.C.field K L
    (locInProof_2.words' F P.C).1 ‹_› G.top j hj.1
  obtain ⟨hA, I', hI', -, -, hd⟩ := locInProof_2.topFilter_2 F P j hj
  choose g hg using fun a : regularOff j => ((iffIff_11 j a).1 a.2).imp fun _ h => h.2
  have inj : Function.Injective j := j.injective
  let φ : regularOff j →+* P.C.field :=
    { toFun := g
      map_one' := inj (by simp [hg])
      map_mul' := fun a b => inj (by simp [hg])
      map_zero' := inj (by simp [hg])
      map_add' := fun a b => inj (by simp [hg]) }
  obtain ⟨t, ht⟩ := hj.1
  have ho := orderIdentity_6 (x := x) (h3 x.1.valuationSubring fun f => (G.point f).trans (hj.2 f).symm) (τ := ι t)
    ((congrArg _ (h1 t)).trans ((hahnSeries.orderIdentity_16 F K _).trans ht))
  have := hA.1
  obtain ⟨τ, hτ⟩ := existsHASubalgebra (regularOff j) (ι.comp φ) ho
    (fun a => (h1 (g a)).trans (congrArg (hahnSeries.toFunAlgebraMap_3 F K) (hg a))) h2
  obtain rfl : I = I' := Ideal.ext fun a => (hI _ a (hg a)).trans (hI' _ a (hg a)).symm
  exact ⟨_, τ, hτ, G.degree.trans hd.symm, fun a ha => G.divisor _ ((hI _ a (hg a)).1 ha)⟩

end Arithmetic.FunctionFieldValuations.LaurentExpansions
