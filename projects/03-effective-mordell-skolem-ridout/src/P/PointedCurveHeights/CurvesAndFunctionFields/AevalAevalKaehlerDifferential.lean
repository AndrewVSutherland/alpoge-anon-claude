import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace hballFiniteDimensional

open Polynomial Polynomial.Bivariate

def natDegreeLeIffCoeffEqZeroCoeffEq {k : Type} [Field k] (g : k[X][X]) : k[X][X] := swap (derivative (swap g))

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma addIdentity_352 (a b : k[X][X]) : natDegreeLeIffCoeffEqZeroCoeffEq (a + b) = natDegreeLeIffCoeffEqZeroCoeffEq a + natDegreeLeIffCoeffEqZeroCoeffEq b := by
  simp only [natDegreeLeIffCoeffEqZeroCoeffEq, map_add]

lemma mulEqAdd_33 (a b : k[X][X]) : natDegreeLeIffCoeffEqZeroCoeffEq (a * b) = a * natDegreeLeIffCoeffEqZeroCoeffEq b + natDegreeLeIffCoeffEqZeroCoeffEq a * b := by
  simp only [natDegreeLeIffCoeffEqZeroCoeffEq, map_mul, derivative_mul, map_add, swap_swap_apply]
  ring

lemma polynomialEqAeval (g : k[X][X]) (h : k[X]) :
    derivative (aeval g h) = aeval g (derivative h) * derivative g := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n c =>
    simp only [aeval_monomial, derivative_monomial, Polynomial.algebraMap_apply, derivative_mul,
      derivative_C, zero_mul, zero_add, derivative_pow, map_mul, map_natCast]
    ring

lemma aevalIdentity_615 (g : k[X][X]) (h : k[X]) : natDegreeLeIffCoeffEqZeroCoeffEq (aeval g h) = aeval g (derivative h) * natDegreeLeIffCoeffEqZeroCoeffEq g := by
  simp only [natDegreeLeIffCoeffEqZeroCoeffEq, ← Polynomial.aeval_algHom_apply, polynomialEqAeval, map_mul, swap_swap_apply]

lemma aevalAevalEqAeval_6 (t x : K) (n : ℕ) (p : k[X]) :
    aevalAeval t x (monomial n p) = aeval t p * x ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]

lemma monomialIdentity_58 (n : ℕ) (p : k[X]) : natDegreeLeIffCoeffEqZeroCoeffEq (monomial n p) = monomial n (derivative p) := by
  simp only [natDegreeLeIffCoeffEqZeroCoeffEq, swap_monomial, derivative_mul, derivative_C, mul_zero, add_zero, derivative_map,
    map_mul, swap_map_C, swap_C, Polynomial.map_pow, map_X, C_mul_X_pow_eq_monomial]

lemma kaehlerDifferentialEqAevalAeval (t x : K) (g : k[X][X]) :
    KaehlerDifferential.D k K (aevalAeval t x g) =
      aevalAeval t x (derivative g) • KaehlerDifferential.D k K x +
        aevalAeval t x (natDegreeLeIffCoeffEqZeroCoeffEq g) • KaehlerDifferential.D k K t := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, addIdentity_352, hp, hq, add_smul]
    abel
  | monomial n p =>
    rw [aevalAevalEqAeval_6, monomialIdentity_58, aevalAevalEqAeval_6, derivative_monomial,
      aevalAevalEqAeval_6, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [map_mul, map_natCast, smul_smul, ← Nat.cast_smul_eq_nsmul K]
    rw [mul_assoc (aeval t p), mul_comm (x ^ n)]

end hballFiniteDimensional

namespace hballFiniteDimensional

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma algebraMapMemAdjoin (t x : K) (g : k[X][X]) :
    aevalAeval t x g ∈ Algebra.adjoin k ({t, x} : Set K) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n p =>
    rw [aevalAevalEqAeval_6]
    refine mul_mem ?_ (pow_mem (Algebra.subset_adjoin (by simp)) _)
    exact Algebra.adjoin_mono (by simp) (Polynomial.aeval_mem_adjoin_singleton k t)

lemma aevalAevalEqA (t x a : K) (ha : a ∈ Algebra.adjoin k ({t, x} : Set K)) :
    ∃ g : k[X][X], aevalAeval t x g = a := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ⟨C (Polynomial.X : k[X]), aevalAeval_X _ _⟩
    · rw [Set.mem_singleton_iff] at hy
      exact ⟨Polynomial.X, by rw [aevalAeval_Y, hy]⟩
  | algebraMap c => exact ⟨algebraMap k _ c, AlgHom.commutes _ _⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, rfl⟩ := ha
    obtain ⟨h, rfl⟩ := hb
    exact ⟨g + h, map_add _ _ _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨g, rfl⟩ := ha
    obtain ⟨h, rfl⟩ := hb
    exact ⟨g * h, map_mul _ _ _⟩

lemma intermediateFieldSubsetE (t x : K) (W : ValuationSubring K) (hW : ∀ c : k, algebraMap k K c ∈ W)
    (ht : t ∈ W) (hx : x ∈ W) (a : K) (ha : a ∈ Algebra.adjoin k ({t, x} : Set K)) : a ∈ W := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ht
    · rw [Set.mem_singleton_iff] at hy
      exact hy ▸ hx
  | algebraMap c => exact hW c
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

lemma intermediateFieldEqTop (t x : K) (W : ValuationSubring K)
    (hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k ({t, x} : Set K), W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k ({t, x} : Set K)) :
    IntermediateField.adjoin k⟮t⟯ {x} = ⊤ := by
  set E := IntermediateField.adjoin k⟮t⟯ {x}
  have hA : ∀ a ∈ Algebra.adjoin k ({t, x} : Set K), a ∈ E := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | hy
      · have := E.algebraMap_mem (AdjoinSimple.gen k y)
        rwa [AdjoinSimple.algebraMap_gen] at this
      · rw [Set.mem_singleton_iff] at hy
        exact hy ▸ IntermediateField.mem_adjoin_simple_self _ _
    | algebraMap c =>
      rw [IsScalarTower.algebraMap_apply k k⟮t⟯ K]
      exact E.algebraMap_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  have hW : ∀ y ∈ W, y ∈ E := by
    intro y hy
    obtain ⟨u, hu, hvImpl, huy⟩ := hloc y hy
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hvImpl
    have : y = u * y / u := by field_simp
    rw [this]
    exact div_mem (hA _ huy) (hA _ hu)
  rw [eq_top_iff]
  intro y _
  rcases W.mem_or_inv_mem y with h | h
  · exact hW y h
  · simpa using inv_mem (hW _ h)

end hballFiniteDimensional

namespace hballFiniteDimensional

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma low (t x : K) (htrImpl : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (htop : IntermediateField.adjoin k⟮t⟯ {x} = ⊤) (r : k[X][X])
    (hr : r.natDegree < Module.finrank k⟮t⟯ K) (h0 : aevalAeval t x r = 0) : r = 0 := by
  set ρ : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom
  have hρ : ∀ a, algebraMap k⟮t⟯ K (ρ a) = aeval t a := fun a => by
    simp only [ρ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
      AdjoinSimple.algebraMap_gen]
  have hinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hNeInProof
    apply htrImpl
    exact ⟨a, hNeInProof, by rw [← hρ, ha, map_zero]⟩
  have heval : ∀ r : k[X][X], aeval x (r.map ρ) = aevalAeval t x r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq]
    | monomial n p => rw [Polynomial.map_monomial, aeval_monomial, aevalAevalEqAeval_6, hρ]
  have hint : IsIntegral k⟮t⟯ x := IsIntegral.of_finite _ _
  have hdegImpl : (minpoly k⟮t⟯ x).natDegree = Module.finrank k⟮t⟯ K := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  apply Polynomial.map_injective ρ hinj
  rw [Polynomial.map_zero]
  by_contra hNeInProof
  have h1 := minpoly.degree_le_of_ne_zero k⟮t⟯ x hNeInProof (by rw [heval, h0])
  have h2 := Polynomial.natDegree_le_natDegree h1
  have h3 : (r.map ρ).natDegree ≤ r.natDegree := Polynomial.natDegree_map_le
  omega

lemma cardEqLinearMap (t x : K) (f : k[X][X]) (hmonImpl : f.Monic) (rEqZero : aevalAeval t x f = 0) (hf1 : f ≠ 1)
    (hlowImpl : ∀ r : k[X][X], r.natDegree < f.natDegree → aevalAeval t x r = 0 → r = 0)
    (e : k[X][X]) (he : aevalAeval t x e = 0) : ∃ q, e = f * q := by
  refine ⟨e /ₘ f, ?_⟩
  have hsum := modByMonic_add_div e f
  have hm : e %ₘ f = 0 := by
    refine hlowImpl _ (natDegree_modByMonic_lt e hmonImpl hf1) ?_
    have h := congrArg (aevalAeval t x) hsum
    rwa [map_add, map_mul, he, rEqZero, zero_mul, add_zero] at h
  rw [hm, zero_add] at hsum
  exact hsum.symm

end hballFiniteDimensional

namespace hballFiniteDimensional

open Polynomial Polynomial.Bivariate IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma algebraMapLocalization [PerfectField k] (t x : K) (W : ValuationSubring K) (f : k[X][X])
    (hW : ∀ c : k, algebraMap k K c ∈ W) (ht : t ∈ W) (hx : x ∈ W)
    (rEqZero : aevalAeval t x f = 0)
    (hkerImpl : ∀ e, aevalAeval t x e = 0 → ∃ q, e = f * q)
    (hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k ({t, x} : Set K), W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k ({t, x} : Set K))
    [IsDiscreteValuationRing W]
    (hball : ∀ τ : K, (∀ g, g ∈ tailGt k W τ ↔ W.valuation g ≤ W.valuation τ) ∧
      (τ ≠ 0 → FiniteDimensional k (Arithmetic.SmoothCurve.Quot (tailGt k W 1) (tailGt k W τ))))
    (hF : W.valuation (aevalAeval t x (derivative f)) < 1)
    (hG : W.valuation (aevalAeval t x (natDegreeLeIffCoeffEqZeroCoeffEq f)) < 1) : False := by
  classical
  set φ := aevalAeval (R := k) t x with hφ
  have hEqInProof_52 : ∀ g, φ g ∈ W := fun g => intermediateFieldSubsetE t x W hW ht hx _ (algebraMapMemAdjoin t x g)
  let toRingHomCodRestrict_3 : k[X][X] →+* W := φ.toRingHom.codRestrict W.toSubring (fun g => hEqInProof_52 g)
  let ψ : k[X][X] →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp toRingHomCodRestrict_3
  have finsuppSingle_54 : ∀ g, ψ g = 0 ↔ W.valuation (φ g) < 1 := by
    intro g
    exact (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff _)
  let δ : IsLocalRing.ResidueField W → IsLocalRing.ResidueField W → k[X][X] →
      IsLocalRing.ResidueField W := fun α β g => α * ψ (natDegreeLeIffCoeffEqZeroCoeffEq g) + β * ψ (derivative g)
  have hMulEqResidue : ∀ α β a b, δ α β (a * b) = ψ a * δ α β b + ψ b * δ α β a := by
    intro α β a b
    simp only [δ, mulEqAdd_33, derivative_mul, map_add, map_mul]
    ring
  have hSubIdentity_11 : ∀ α β a b, δ α β (a - b) = δ α β a - δ α β b := by
    intro α β a b
    simp only [δ, natDegreeLeIffCoeffEqZeroCoeffEq, map_sub]
    ring
  have hAevalIdentity_207 : ∀ α β g (p : k[X]), δ α β (aeval g p) = ψ (aeval g (derivative p)) * δ α β g := by
    intro α β g p
    simp only [δ, aevalIdentity_615, polynomialEqAeval, map_mul]
    ring
  have hAevalAeval_2 : ∀ α β, δ α β f = 0 := by
    intro α β
    simp only [δ]
    rw [(finsuppSingle_54 _).2 hG, (finsuppSingle_54 _).2 hF]
    ring
  have hMapZeroIdentity : ψ f = 0 := (finsuppSingle_54 f).2 (by rw [rEqZero, map_zero]; exact zero_lt_one)
  have hAevalAeval_3 : ∀ α β e, φ e = 0 → δ α β e = 0 := by
    intro α β e he
    obtain ⟨q, rfl⟩ := hkerImpl e he
    rw [hMulEqResidue, hAevalAeval_2, hMapZeroIdentity]
    ring
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  obtain ⟨u, hu, huv, hAevalAeval_9⟩ := hloc (ϖ : K) ϖ.2
  obtain ⟨π, hπ⟩ := aevalAevalEqA t x _ hAevalAeval_9
  have hElimInrIdentity : u ∈ W := intermediateFieldSubsetE t x W hW ht hx u hu
  have hIsUnitEqValuationEqOneIff : IsUnit (⟨u, hElimInrIdentity⟩ : W) := (W.valuation_eq_one_iff _).2 huv
  have hIrreducibleEqBy : Irreducible (toRingHomCodRestrict_3 π) := by
    have : toRingHomCodRestrict_3 π = ⟨u, hElimInrIdentity⟩ * ϖ := Subtype.ext hπ
    rw [this]
    exact (irreducible_isUnit_mul hIsUnitEqValuationEqOneIff).2 hϖ
  have hMapNeZeroIffDistinct_2 : ψ π = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hIrreducibleEqBy.not_isUnit)
  have hDistEqBy_3 : ∀ α β, δ α β π = 0 → ∀ e, ψ e = 0 → δ α β e = 0 := by
    intro α β hValueNeZero e he
    have hmem : toRingHomCodRestrict_3 e ∈ IsLocalRing.maximalIdeal W := (IsLocalRing.residue_eq_zero_iff _).1 he
    rw [hIrreducibleEqBy.maximalIdeal_eq, Ideal.mem_span_singleton'] at hmem
    obtain ⟨w, hw⟩ := hmem
    obtain ⟨v, hvImpl, hvv, hvw⟩ := hloc (w : K) w.2
    obtain ⟨ũ, hAevalAeval_5⟩ := aevalAevalEqA t x v hvImpl
    obtain ⟨ã, hAevalAeval_11⟩ := aevalAevalEqA t x _ hvw
    have hkerel : φ (ũ * e - π * ã) = 0 := by
      have hw' : (w : K) * φ π = φ e := congrArg Subtype.val hw
      rw [map_sub, map_mul, map_mul, hAevalAeval_5, hAevalAeval_11, ← hw']
      ring
    have h1 := hAevalAeval_3 α β _ hkerel
    rw [hSubIdentity_11, hMulEqResidue, hMulEqResidue, he, hMapNeZeroIffDistinct_2, hValueNeZero] at h1
    have hNeInProof : ψ ũ ≠ 0 := by
      refine (IsLocalRing.residue_ne_zero_iff_isUnit _).2 ((W.valuation_eq_one_iff _).2 ?_)
      show W.valuation (φ ũ) = 1
      rw [hAevalAeval_5]
      exact hvv
    have h2 : ψ ũ * δ α β e = 0 := by
      rw [← h1]
      ring
    exact (mul_eq_zero.1 h2).resolve_left hNeInProof
  let _ : Algebra k (IsLocalRing.ResidueField W) := (ψ.comp (algebraMap k k[X][X])).toAlgebra
  have hAevalIdentity_206 : ∀ g (p : k[X]), ψ (aeval g p) = aeval (ψ g) p := by
    intro g p
    rw [aeval_def, aeval_def, hom_eval₂]
    rfl
  have halg : ∀ g, IsAlgebraic k (ψ g) := by
    intro g
    set τ := φ π
    have inlInProof_57 : τ ≠ 0 := fun h => hIrreducibleEqBy.ne_zero (Subtype.ext h)
    have hτ1 : W.valuation τ < 1 := (finsuppSingle_54 π).1 hMapNeZeroIffDistinct_2
    obtain ⟨hb1, -⟩ := hball 1
    obtain ⟨hSubmoduleDepIdentity_2, hfd⟩ := hball τ
    have := hfd inlInProof_57
    have hmem : ∀ p : k[X], aeval (φ g) p ∈ tailGt k W 1 := by
      intro p
      rw [hb1, map_one, aeval_algHom_apply]
      exact (W.valuation_le_one_iff _).2 (hEqInProof_52 _)
    let L : k[X] →ₗ[k] Arithmetic.SmoothCurve.Quot (tailGt k W 1) (tailGt k W τ) :=
      ((tailGt k W τ).submoduleOf (tailGt k W 1)).mkQ ∘ₗ
        LinearMap.codRestrict (tailGt k W 1) (aeval (φ g)).toLinearMap hmem
    have hL : ¬ Function.Injective L := by
      intro hinj
      have := Module.Finite.of_injective L hinj
      have := Module.Finite.finite_basis (Polynomial.basisMonomials k)
      exact not_finite ℕ
    rw [injective_iff_map_eq_zero] at hL
    push Not at hL
    obtain ⟨p, hp, hp0⟩ := hL
    refine ⟨p, hp0, ?_⟩
    rw [← hAevalIdentity_206, finsuppSingle_54, ← aeval_algHom_apply]
    have hinImpl : aeval (φ g) p ∈ tailGt k W τ :=
      (Submodule.Quotient.mk_eq_zero _ (x := (⟨aeval (φ g) p, hmem p⟩ : tailGt k W 1))).1 hp
    exact lt_of_le_of_lt ((hSubmoduleDepIdentity_2 _).1 hinImpl) hτ1
  have hsep : ∀ α β, δ α β π = 0 → ∀ g, δ α β g = 0 := by
    intro α β hValueNeZero g
    have hint := (halg g).isIntegral
    have hps : (minpoly k (ψ g)).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hint)
    have hp0 : ψ (aeval g (minpoly k (ψ g))) = 0 := by
      rw [hAevalIdentity_206]
      exact minpoly.aeval k _
    have h1 := hDistEqBy_3 α β hValueNeZero _ hp0
    rw [hAevalIdentity_207, hAevalIdentity_206] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hps.aeval_derivative_ne_zero (minpoly.aeval k _))
  have hCX : ∀ α β, δ α β (C Polynomial.X) = α := by
    intro α β
    simp [δ, natDegreeLeIffCoeffEqZeroCoeffEq, swap_X]
  have hX : ∀ α β, δ α β Polynomial.X = β := by
    intro α β
    simp [δ, natDegreeLeIffCoeffEqZeroCoeffEq, swap_Y]
  have h1 : δ (ψ (derivative π)) (-ψ (natDegreeLeIffCoeffEqZeroCoeffEq π)) π = 0 := by
    simp only [δ]
    ring
  have hb : ψ (natDegreeLeIffCoeffEqZeroCoeffEq π) = 0 := by
    have := hsep _ _ h1 Polynomial.X
    rw [hX] at this
    exact neg_eq_zero.1 this
  have h2 : δ 1 0 π = 0 := by
    simp only [δ]
    rw [hb]
    ring
  have h3 := hsep 1 0 h2 (C Polynomial.X)
  rw [hCX] at h3
  exact one_ne_zero h3

end hballFiniteDimensional

theorem hballFiniteDimensional : ArithmeticConditionCondition_77 := by
  intro iSupConstZero hPl k K _ _ _ _ valuationAlgebraMap_6 t x W f htsImpl hW htWImpl hxW hmonImpl hdegImpl rEqZero hloc s
  classical
  obtain ⟨hfin, -, hbij⟩ := iSupConstZero k K valuationAlgebraMap_6
  obtain ⟨-, -, -, hAevalIdentity_99⟩ := hPl k K valuationAlgebraMap_6
  obtain ⟨isDiscreteValuationRingComap_4, hball⟩ := hAevalIdentity_99 W hW
  have : FiniteDimensional (IntermediateField.adjoin k {t}) K := hfin t htsImpl.1
  set F := Polynomial.aevalAeval t x (Polynomial.derivative f) with hArgIdentity
  set G := Polynomial.aevalAeval t x (hballFiniteDimensional.natDegreeLeIffCoeffEqZeroCoeffEq f) with hGdef
  have hrel : F • KaehlerDifferential.D k K x + G • KaehlerDifferential.D k K t = 0 := by
    rw [← hballFiniteDimensional.kaehlerDifferentialEqAevalAeval, rEqZero, map_zero]
  have hDt : KaehlerDifferential.D k K t ≠ 0 := by
    intro h
    have := (hbij t htsImpl).1 (a₁ := 1) (a₂ := 0) (by simp [h])
    exact one_ne_zero this
  have hProjectiveVarietiesBound := hballFiniteDimensional.intermediateFieldSubsetE t x W hW htWImpl hxW
  have hFW : F ∈ W := hProjectiveVarietiesBound _ (hballFiniteDimensional.algebraMapMemAdjoin t x _)
  have hAevalNeZero_5 : G ∈ W := hProjectiveVarietiesBound _ (hballFiniteDimensional.algebraMapMemAdjoin t x _)
  have hf1 : f ≠ 1 := by
    rintro rfl
    simp at rEqZero
  have htop := hballFiniteDimensional.intermediateFieldEqTop t x W hloc
  have hkerImpl := hballFiniteDimensional.cardEqLinearMap t x f hmonImpl rEqZero hf1
    (fun r hr h0 => hballFiniteDimensional.low t x htsImpl.1 htop r (hdegImpl ▸ hr) h0)
  have hsmooth : W ≠ ⊤ → ¬ (W.valuation F < 1 ∧ W.valuation G < 1) := by
    rintro hNeInProof ⟨h1, h2⟩
    have := (isDiscreteValuationRingComap_4 hNeInProof).1
    exact hballFiniteDimensional.algebraMapLocalization t x W f hW htWImpl hxW rEqZero hkerImpl hloc hball h1 h2
  have hz : W.valuation (0 : K) < 1 := by
    rw [map_zero]
    exact zero_lt_one
  constructor
  · intro hs
    by_cases hWNeTop : W = ⊤
    · rw [hWNeTop]
      exact ValuationSubring.mem_top _
    have hF0 : F ≠ 0 := by
      intro hF0
      rw [hF0, zero_smul, zero_add, smul_eq_zero] at hrel
      rcases hrel with hG0Impl | hD
      · exact hsmooth hWNeTop ⟨hF0 ▸ hz, hG0Impl ▸ hz⟩
      · exact hDt hD
    let ω := F⁻¹ • KaehlerDifferential.D k K t
    let N : Submodule k Ω[K⁄k] :=
      { carrier := {z | ∃ w ∈ W, z = w • ω}
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, add_mem ha hb, (add_smul _ _ _).symm⟩
        zero_mem' := ⟨0, zero_mem _, (zero_smul _ _).symm⟩
        smul_mem' := by
          rintro c _ ⟨a, ha, rfl⟩
          refine ⟨algebraMap k K c * a, mul_mem (hW c) ha, ?_⟩
          rw [← smul_smul, algebraMap_smul] }
    have hNW : ∀ w ∈ W, ∀ z ∈ N, w • z ∈ N := by
      rintro w hw _ ⟨a, ha, rfl⟩
      exact ⟨w * a, mul_mem hw ha, smul_smul _ _ _⟩
    have hDA : ∀ a ∈ Algebra.adjoin k ({t, x} : Set K), KaehlerDifferential.D k K a ∈ N := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with rfl | hy
        · refine ⟨F, hFW, ?_⟩
          rw [smul_smul, mul_inv_cancel₀ hF0, one_smul]
        · rw [Set.mem_singleton_iff] at hy
          subst hy
          refine ⟨-G, neg_mem hAevalNeZero_5, ?_⟩
          have h1 : F • KaehlerDifferential.D k K y = -(G • KaehlerDifferential.D k K t) :=
            eq_neg_of_add_eq_zero_left hrel
          calc KaehlerDifferential.D k K y
              = F⁻¹ • (F • KaehlerDifferential.D k K y) := by
                rw [smul_smul, inv_mul_cancel₀ hF0, one_smul]
            _ = -G • ω := by
                rw [h1, smul_neg, smul_smul, neg_smul, smul_smul, mul_comm]
      | algebraMap c => exact ⟨0, zero_mem _, by simp⟩
      | add a b _ _ ha hb => simpa using N.add_mem ha hb
      | mul a b ha' hb' ha hb =>
        rw [Derivation.leibniz]
        exact N.add_mem (hNW a (hProjectiveVarietiesBound a ha') _ hb) (hNW b (hProjectiveVarietiesBound b hb') _ ha)
    have hDW : ∀ u ∈ W, KaehlerDifferential.D k K u ∈ N := by
      intro u hu
      obtain ⟨a, ha, hav, hau⟩ := hloc u hu
      have ha0 : a ≠ 0 := by
        rintro rfl
        simp at hav
      have hai : a⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, hav, inv_one])
      have : KaehlerDifferential.D k K u = a⁻¹ • (KaehlerDifferential.D k K (a * u) -
          u • KaehlerDifferential.D k K a) := by
        rw [Derivation.leibniz, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      rw [this]
      exact hNW _ hai _ (N.sub_mem (hDA _ hau) (hNW u hu _ (hDA a ha)))
    have hle : formsOn k (W : Set K) ≤ N := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, hc, u, hu, rfl⟩
      exact hNW c hc _ (hDW u hu)
    obtain ⟨w, hw, hweqImpl⟩ := hle hs
    have hMulMemAdjoin : s = w * F⁻¹ := (hbij t htsImpl).1 (by simp only; rw [hweqImpl, smul_smul])
    rw [hMulMemAdjoin, mul_assoc, inv_mul_cancel₀ hF0, mul_one]
    exact hw
  · intro hsF
    by_cases hWNeTop : W = ⊤
    · exact Submodule.subset_span ⟨s, by rw [hWNeTop]; exact ValuationSubring.mem_top _, t, htWImpl, rfl⟩
    have hunit : ∀ z ∈ W, ¬ W.valuation z < 1 → z⁻¹ ∈ W ∧ z ≠ 0 := by
      intro z hz hlt
      have h1 : W.valuation z = 1 :=
        le_antisymm ((W.valuation_le_one_iff z).2 hz) (not_lt.1 hlt)
      refine ⟨(W.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one]), ?_⟩
      rintro rfl
      simp at h1
    by_cases depInProof_134 : W.valuation F < 1
    · obtain ⟨hLe_48, hG0Impl⟩ := hunit G hAevalNeZero_5 (fun h => hsmooth hWNeTop ⟨depInProof_134, h⟩)
      have h1 : G • KaehlerDifferential.D k K t = -(F • KaehlerDifferential.D k K x) :=
        eq_neg_of_add_eq_zero_right hrel
      refine Submodule.subset_span ⟨-(s * F * G⁻¹), neg_mem (mul_mem hsF hLe_48), x, hxW, ?_⟩
      calc s • KaehlerDifferential.D k K t
          = (s * G⁻¹) • (G • KaehlerDifferential.D k K t) := by
            rw [smul_smul, mul_assoc, inv_mul_cancel₀ hG0Impl, mul_one]
        _ = _ := by
            rw [h1, smul_neg, smul_smul, neg_smul]
            congr 2
            ring
    · obtain ⟨hFi, hF0⟩ := hunit F hFW depInProof_134
      refine Submodule.subset_span ⟨s * F * F⁻¹, mul_mem hsF hFi, t, htWImpl, ?_⟩
      rw [mul_assoc, mul_inv_cancel₀ hF0, mul_one]

end Arithmetic.SmoothCurve
