module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.AbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry NumberField MvPolynomial

section SystemLeadCondition

variable {σ R A : Type*} [CommRing R] [CommRing A]

private noncomputable def mvPolynomialInProof_826 (p : MvPolynomial σ R) (i : σ) (n : ℕ) :
    MvPolynomial σ R :=
  ∑ α ∈ p.support, monomial α (p.coeff α) * X i ^ (n - α.degree)

private theorem mvPolynomialIsHomogeneous_62 (p : MvPolynomial σ R) (i : σ) {n : ℕ}
    (hn : p.totalDegree ≤ n) : (mvPolynomialInProof_826 p i n).IsHomogeneous n := by
  classical
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have hα' : α.degree ≤ n := le_trans (le_totalDegree hα) hn
  have h := (isHomogeneous_monomial (d := α) (p.coeff α) rfl).mul
    (isHomogeneous_X_pow i (n - α.degree))
  rwa [Nat.add_sub_cancel' hα'] at h

private theorem prodEqDegree (α : σ →₀ ℕ) (s : A) (z : σ → A) :
    (α.prod fun j e => (s * z j) ^ e) = s ^ α.degree * α.prod fun j e => z j ^ e := by
  simp only [mul_pow, Finsupp.prod_mul]
  congr 1
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rfl

private theorem evalIdentity_356 (φ : R →+* A) (p : MvPolynomial σ R) (i : σ) {n : ℕ}
    (hn : p.totalDegree ≤ n) (s : A) (z : σ → A) (hz : z i = 1) :
    eval₂ φ (fun j => s * z j) (mvPolynomialInProof_826 p i n) = s ^ n * eval₂ φ z p := by
  classical
  conv_rhs => rw [p.as_sum]
  simp only [mvPolynomialInProof_826, ← coe_eval₂Hom, map_sum, map_mul, map_pow, eval₂Hom_X',
    eval₂Hom_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hα' : α.degree ≤ n := le_trans (le_totalDegree hα) hn
  have hs : s ^ n = s ^ α.degree * s ^ (n - α.degree) := by
    rw [← pow_add, Nat.add_sub_cancel' hα']
  rw [prodEqDegree, hz, mul_one, hs]
  ring

end SystemLeadCondition

namespace SchemeToBaseSpecToBaseData

variable {k : Type} [Field k] (V : SchemeToBaseSpecToBaseData k)

private theorem regAtGtCoord (b : Fin (V.M + 1)) (p : MvPolynomial (Fin (V.M + 1)) k)
    {z : V.X} (hz : z ∈ (V.chartImpl b).1) :
    RegAt z (aeval (fun i => V.coord i / V.coord b) p) :=
  (V.hChartIff b _).2 (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩) z hz

end SchemeToBaseSpecToBaseData

private theorem isUnitInProof_79 {Y : Scheme} [IsIntegral Y] {x : Y}
    {c : Y.presheaf.stalk x} {y : Y.functionField} (hc : algebraMap _ _ c = y) (hy : y ≠ 0)
    (hinv : RegAt x y⁻¹) : IsUnit c := by
  obtain ⟨d, hd⟩ := hinv
  have h : c * d = 1 := IsFractionRing.injective (Y.presheaf.stalk x) Y.functionField (by
    rw [map_mul, map_one, hc, hd, mul_inv_cancel₀ hy])
  exact isUnit_iff_exists_inv.2 ⟨d, h⟩

theorem zeroLocusChart : NumberFieldIdealSheafDataCondition_10 := by
  intro k _ _ V D x hx
  classical
  obtain ⟨b₀, hx₀⟩ := V.hChartMembership x
  have hxZImpl : x ∉ V.X.zeroLocus (U := (V.chartImpl b₀).1) (D.ideal (V.chartImpl b₀)) := by
    rwa [← D.mem_support_iff_of_mem hx₀]
  obtain ⟨f, hfDImpl, hfx⟩ : ∃ f ∈ D.ideal (V.chartImpl b₀), x ∈ V.X.basicOpen f := by
    by_contra h
    push Not at h
    exact hxZImpl ((Scheme.mem_zeroLocus_iff _ _ _).2 h)
  have : Nonempty (V.chartImpl b₀).1 := ⟨⟨x, hx₀⟩⟩
  set submoduleZMod_8 : V.K := V.X.germToFunctionField (V.chartImpl b₀).1 f with hfK
  have hgerm : ∀ z (hz : z ∈ (V.chartImpl b₀).1),
      algebraMap _ V.K (V.X.presheaf.germ (V.chartImpl b₀).1 z hz f) = submoduleZMod_8 := fun z hz =>
    Scheme.algebraMap_germ_eq_germToFunctionField _ hz f
  have hmem : submoduleZMod_8 ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b₀) :=
    (V.hChartIff b₀ submoduleZMod_8).1 fun z hz => ⟨_, hgerm z hz⟩
  rw [Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  replace hP : aeval (fun i => V.coord i / V.coord b₀) P = submoduleZMod_8 := hP
  obtain ⟨⟨β, hβ⟩, hint⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 k)) P.coeffs
  obtain ⟨Q, hQ⟩ :
      C (algebraMap (𝓞 k) k β) * P ∈
        Set.range (MvPolynomial.map (algebraMap (𝓞 k) k)) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun a ha => ?_
    obtain ⟨α, hα, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 ha
    rw [coeff_C_mul]
    have hNeInProof : P.coeff α ≠ 0 := by
      intro h0
      rw [MvPolynomial.mem_support_iff, coeff_C_mul, h0, mul_zero] at hα
      exact hα rfl
    obtain ⟨r, hr⟩ := hint _ (MvPolynomial.coeff_mem_coeffs _ hNeInProof)
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  have filterInProof_54 : algebraMap (𝓞 k) k β ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective (𝓞 k) k)]
    exact nonZeroDivisors.ne_zero hβ
  set algebraicClosureInProof_21 : V.K := algebraMap k V.K (algebraMap (𝓞 k) k β) with realInProof_93
  have hMapNeZeroDistinct_15 : algebraicClosureInProof_21 ≠ 0 := (map_ne_zero _).2 filterInProof_54
  set n := Q.totalDegree
  have heval : ∀ m, n ≤ m → ∀ b : Fin (V.M + 1),
      aeval (fun i => V.coord i / V.coord b)
          ((mvPolynomialInProof_826 Q b₀ m).map (algebraMap (𝓞 k) k)) =
        (V.coord b₀ / V.coord b) ^ m * (algebraicClosureInProof_21 * submoduleZMod_8) := by
    intro m hm b
    have hfunImpl : (fun i => V.coord i / V.coord b) =
        fun i => V.coord b₀ / V.coord b * (V.coord i / V.coord b₀) := by
      funext i
      field_simp [V.coordNeZero b, V.coordNeZero b₀]
    rw [aeval_def, eval₂_map, hfunImpl, evalIdentity_356 _ _ _ hm _ _
      (div_self (V.coordNeZero b₀)), ← eval₂_map, ← aeval_def, hQ, map_mul, aeval_C, hP]
  have hG : (mvPolynomialInProof_826 Q b₀ (n + 1)).IsHomogeneous (n + 1) :=
    mvPolynomialIsHomogeneous_62 Q b₀ (Nat.le_succ n)
  have hRegAtIdentity_2 : ∀ b z, z ∈ (V.chartImpl b).1 → RegAt z algebraicClosureInProof_21 := fun b z hz => by
    simpa [aeval_C, realInProof_93] using V.regAtGtCoord b (C (algebraMap (𝓞 k) k β)) hz
  refine ⟨mvPolynomialInProof_826 Q b₀ (n + 1), n + 1, hG, ⟨⟨n + 1, hG⟩, fun z hz b hzb => ?_⟩,
    fun b hxb => ?_⟩
  · obtain ⟨cs, hcs⟩ := (V.chartIffMvPolynomial b z).1 hzb b₀
    by_cases hzUImpl : z ∈ (V.chartImpl b₀).1
    · have hzZ := (D.mem_support_iff_of_mem hzUImpl).1 hz
      have hfz : V.X.presheaf.germ (V.chartImpl b₀).1 z hzUImpl f ∈
          IsLocalRing.maximalIdeal (V.X.presheaf.stalk z) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          ← Scheme.mem_basicOpen _ _ z hzUImpl]
        exact (Scheme.mem_zeroLocus_iff _ _ _).1 hzZ f hfDImpl
      obtain ⟨cβ, hSumIdentity_3⟩ := hRegAtIdentity_2 b z hzb
      refine ⟨cs ^ (n + 1) * cβ * V.X.presheaf.germ (V.chartImpl b₀).1 z hzUImpl f,
        Ideal.mul_mem_left _ _ hfz, ?_⟩
      rw [heval (n + 1) n.le_succ b, map_mul, map_mul, map_pow, hcs, hSumIdentity_3, hgerm, mul_assoc]
    · have hIsLocalRingEqBy_4 : cs ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk z) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨d, hd⟩ := hu.exists_right_inv
        apply hzUImpl
        refine (V.chartIffMvPolynomial b₀ z).2 fun i => ?_
        obtain ⟨e, he⟩ := (V.chartIffMvPolynomial b z).1 hzb i
        refine ⟨e * d, ?_⟩
        have hd' : algebraMap _ V.K d = V.coord b / V.coord b₀ := by
          have h1 : algebraMap _ V.K cs * algebraMap _ V.K d = 1 := by
            rw [← map_mul, hd, map_one]
          rw [hcs] at h1
          rw [eq_div_iff (V.coordNeZero b₀)]
          field_simp [V.coordNeZero b, V.coordNeZero b₀] at h1
          linear_combination h1
        rw [map_mul, he, hd']
        field_simp [V.coordNeZero b, V.coordNeZero b₀]
      obtain ⟨c₂, hc₂⟩ :=
        V.regAtGtCoord b ((mvPolynomialInProof_826 Q b₀ n).map (algebraMap (𝓞 k) k)) hzb
      refine ⟨cs * c₂, Ideal.mul_mem_right _ _ hIsLocalRingEqBy_4, ?_⟩
      rw [heval (n + 1) n.le_succ b, map_mul, hcs, hc₂, heval n le_rfl b, pow_succ]
      ring
  · obtain ⟨cs, hcs⟩ := (V.chartIffMvPolynomial b x).1 hxb b₀
    obtain ⟨cβ, hSumIdentity_3⟩ := hRegAtIdentity_2 b x hxb
    have hus : IsUnit cs := isUnitInProof_79 hcs
      (div_ne_zero (V.coordNeZero b₀) (V.coordNeZero b)) (by
        rw [inv_div]; exact (V.chartIffMvPolynomial b₀ x).1 hx₀ b)
    have hIsUnitIdentity_7 : IsUnit cβ := isUnitInProof_79 hSumIdentity_3 hMapNeZeroDistinct_15 (by
      simpa [aeval_C, realInProof_93, map_inv₀] using
        V.regAtGtCoord b (C (algebraMap (𝓞 k) k β)⁻¹) hxb)
    have huf : IsUnit (V.X.presheaf.germ (V.chartImpl b₀).1 x hx₀ f) :=
      (Scheme.mem_basicOpen _ _ x hx₀).1 hfx
    refine ⟨cs ^ (n + 1) * cβ * V.X.presheaf.germ (V.chartImpl b₀).1 x hx₀ f,
      ((hus.pow _).mul hIsUnitIdentity_7).mul huf, ?_⟩
    rw [heval (n + 1) n.le_succ b, map_mul, map_mul, map_pow, hcs, hSumIdentity_3, hgerm, mul_assoc]

end Arithmetic.V.SchemeSetting
