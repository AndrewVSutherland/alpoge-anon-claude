import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.XMemSubmodule

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization Matrix SubgroupRingAutMatrixActionData

namespace RealRangeCondition

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem bijectiveInProof_25 (h : subringMvPolynomial Ω) : Function.Bijective (mapsToIdentity Ω) := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  exact hP ▸ P.bijective

theorem mapNsmulEq (h : subringMvPolynomial Ω) (n : ℕ) (z : V (Fin g)) : mapsToIdentity Ω (n • z) = n • mapsToIdentity Ω z := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  rw [← hP]
  exact map_nsmul P n z

theorem existsSubmodule_43 (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ q ∈ submoduleInProof_19 (Fin g), existsEncArr q = weierstrassPIdentity l := by
  have e : existsEncArr ((fun i => (l.1 i : ℚ)), fun i => (l.2 i : ℚ)) = weierstrassPIdentity l := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [existsEncArr, weierstrassPIdentity]
  exact ⟨_, PadicAlgClRingAutTheory.submoduleIff_7.2 ⟨l, e⟩, e⟩

variable {g' k' k : ℕ} {Γ : Subgroup (RingAut ℂ)} {Y : SubgroupRingAutMatrixActionData g' k' Γ} {X : SubgroupRingAutMatrixActionData g k Γ}

theorem injectiveReal {φ : Hom Y X} (h : φ.IsometrySymRealActionData) : Function.Injective φ.real := by
  refine (injective_iff_map_eq_zero φ.real).2 fun a ha => ?_
  have key : ∀ b, sym a b = 0 := fun b => by rw [← h.isometry, ha]; simp [sym]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa [sym, dotProduct, Pi.single_apply] using key (0, Pi.single i 1)
  · simpa [sym, dotProduct, Pi.single_apply] using key (Pi.single i 1, 0)

end RealRangeCondition

theorem cutLinearMap : SubmoduleEvenCondition → RealRangeCondition := by
  intro cut g k Γ X G W ψ χ g' k' Y φ a b ν hψ hRealIdentity_5 hφ hν hsep hab
  classical
  obtain ⟨hLinear_4, hMatrixIdentity_25⟩ := ψ.linear
  obtain ⟨hLinear_2, hLinearIndependentEqHM⟩ := φ.linear
  obtain ⟨hLinear, hLinear_3⟩ := χ.linear
  have mvPolynomialBound_3 := RealRangeCondition.bijectiveInProof_25 X.pNeEval
  have toNNRealInProof_4 := RealRangeCondition.bijectiveInProof_25 Y.pNeEval
  have rootsInProof_2 := RealRangeCondition.bijectiveInProof_25 W.pNeEval
  have full : (LinearMap.range φ.mvPolynomialDistinct).comap ψ.mvPolynomialDistinct = ⊤ := by
    by_contra hU
    set U := (LinearMap.range φ.mvPolynomialDistinct).comap ψ.mvPolynomialDistinct with hUdef
    have sub : Submodule.span ℝ (existsEncArr '' (U : Set (ZmultiplesCarrier (Fin g)))) ≤ (LinearMap.range φ.real).comap ψ.real := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 hu)
      exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨existsEncArr y, by rw [φ.hRealIdentity, hy, ψ.hRealIdentity]⟩)
    have hcx : SubmoduleSpanCondition_31 X.Ω U := by
      intro v hvImpl w hw
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 (sub hvImpl))
      obtain ⟨y', hy'⟩ := toNNRealInProof_4.2 (Complex.I • mapsToIdentity Y.Ω y)
      refine RealRangeCondition.xMemSubmodule_11 ψ.mvPolynomialDistinct ψ.real ψ.hRealIdentity φ.mvPolynomialDistinct φ.real φ.hRealIdentity w y' (rootsInProof_2.1 ?_)
      rw [hMatrixIdentity_25, hw, Matrix.mulVec_smul, ← hMatrixIdentity_25, ← hy, hLinearIndependentEqHM, hLinearIndependentEqHM, hy', Matrix.mulVec_smul]
    obtain ⟨w, -, hw⟩ := ExplicitAbelianVarieties.SubgroupRingAutMatrixActionData.latticeIff.1 hab
    obtain ⟨x₀, y₀, h₀⟩ := RealRangeCondition.subEqW ψ.mvPolynomialDistinct ψ.real ψ.hRealIdentity φ.mvPolynomialDistinct φ.real
      φ.hRealIdentity w (ν • a) b (by rw [map_nsmul, hw])
    have hE : ν • a - existsEncArr x₀ ∈ Submodule.span ℝ (existsEncArr '' (U : Set (ZmultiplesCarrier (Fin g)))) := by
      refine RealRangeCondition.xMemSubmodule_11 ψ.mvPolynomialDistinct ψ.real ψ.hRealIdentity φ.mvPolynomialDistinct φ.real φ.hRealIdentity _ (b - existsEncArr y₀) ?_
      have e₁ : existsEncArr (ψ.mvPolynomialDistinct x₀) = existsEncArr (φ.mvPolynomialDistinct y₀) + existsEncArr w := by
        rw [← h₀]
        exact (congrArg existsEncArr (add_sub_cancel (φ.mvPolynomialDistinct y₀) (ψ.mvPolynomialDistinct x₀))).symm.trans
          (map_add toFunMapAdd (φ.mvPolynomialDistinct y₀) (ψ.mvPolynomialDistinct x₀ - φ.mvPolynomialDistinct y₀))
      rw [map_sub, map_sub, map_nsmul, ψ.hRealIdentity, φ.hRealIdentity, e₁, hw]
      abel
    obtain ⟨m, hm, hLogLeL⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap x₀
    have hν' : k * m * ν ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero X.ne_zero hm) hν
    obtain ⟨r, hr, hreImpl, F, hF0, hF, hvan⟩ := cut g k Γ X U (k * m * ν) hU hν' hcx
    refine hF0 (hsep r hr hreImpl F hF ?_)
    rintro _ ⟨j, rfl⟩
    have hvImpl : j • ((k * m) • (ν • a - existsEncArr x₀)) ∈ Submodule.span ℝ (existsEncArr '' (U : Set (ZmultiplesCarrier (Fin g)))) :=
      zsmul_mem (nsmul_mem hE _) j
    refine hvan (j • a) _ hvImpl (ExplicitAbelianVarieties.SubgroupRingAutMatrixActionData.latticeIff.2
      ⟨j • (k • (m • x₀)), zsmul_mem (X.exponent _ hLogLeL) j, ?_⟩)
    have e : existsEncArr (j • (k • (m • x₀))) = j • (k • (m • existsEncArr x₀)) := by
      change toFunMapAdd _ = _
      rw [map_zsmul, map_nsmul, map_nsmul]
      rfl
    rw [e]
    module
  have hReal_3 : ∀ u, ∃ y, φ.mvPolynomialDistinct y = ψ.mvPolynomialDistinct u := fun u =>
    LinearMap.mem_range.1 (Submodule.mem_comap.1 (full.ge Submodule.mem_top))
  have hRealIdentity_13 : ∀ x, ∃ y, φ.real y = ψ.real x := by
    have hle : Submodule.span ℝ (Set.range existsEncArr) ≤ (LinearMap.range φ.real).comap ψ.real := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, rfl⟩
      obtain ⟨y, hy⟩ := hReal_3 u
      exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨existsEncArr y, by rw [φ.hRealIdentity, hy, ψ.hRealIdentity]⟩)
    exact fun x => LinearMap.mem_range.1 (Submodule.mem_comap.1 (hle (RealRangeCondition.topIdentity_38.ge Submodule.mem_top)))
  have hInjectiveEqBy_46 : Function.Injective hLinear_2.mulVecLin := by
    intro z z' hz
    obtain ⟨y, rfl⟩ := toNNRealInProof_4.2 z
    obtain ⟨y', rfl⟩ := toNNRealInProof_4.2 z'
    simp only [Matrix.mulVecLin_apply, ← hLinearIndependentEqHM] at hz
    rw [RealRangeCondition.injectiveReal hφ (rootsInProof_2.1 hz)]
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective hLinear_2.mulVecLin (LinearMap.ker_eq_bot.2 hInjectiveEqBy_46)
  have hAevalIdentity_13 : ∀ z, LinearMap.toMatrix' P *ᵥ (hLinear_2 *ᵥ z) = z := fun z => by
    rw [LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hP z
  refine ⟨LinearMap.toMatrix' P * hLinear_4, k' • (hLinear * hLinear_2), ?_, ?_, ?_⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    obtain ⟨x, rfl⟩ := mvPolynomialBound_3.2 v
    obtain ⟨y, hy⟩ := hRealIdentity_13 x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hMatrixIdentity_25, ← hy, hLinearIndependentEqHM,
      hAevalIdentity_13, ← hLinearIndependentEqHM, hy, ← hLinear_3, hRealIdentity_5]
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := ExplicitAbelianVarieties.SubgroupRingAutMatrixActionData.latticeIff.1 hx
    obtain ⟨y, hy⟩ := hReal_3 u
    have hyL : y ∈ Y.lattice := hφ.reflects y (by rw [hy]; exact ψ.lattice u hu)
    obtain ⟨l, hl⟩ := PadicAlgClRingAutTheory.submoduleIff_7.1 (Y.le hyL)
    refine ⟨l, ?_⟩
    rw [← Matrix.mulVec_mulVec, ← hMatrixIdentity_25, ψ.hRealIdentity, ← hy, ← φ.hRealIdentity, hLinearIndependentEqHM, hAevalIdentity_13, hl]
  · intro l
    obtain ⟨q, hq, algebraMapInProof_162⟩ := RealRangeCondition.existsSubmodule_43 l
    refine ⟨existsEncArr (χ.mvPolynomialDistinct (φ.mvPolynomialDistinct (k' • q))),
      ExplicitAbelianVarieties.SubgroupRingAutMatrixActionData.latticeIff.2 ⟨_, χ.lattice _ (φ.lattice _ (Y.exponent q hq)), rfl⟩, ?_⟩
    have e : existsEncArr (k' • q) = k' • existsEncArr q := map_nsmul toFunMapAdd k' q
    rw [← χ.hRealIdentity, ← φ.hRealIdentity, e, map_nsmul, map_nsmul, RealRangeCondition.mapNsmulEq X.pNeEval, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, ← algebraMapInProof_162, ← hLinearIndependentEqHM, ← hLinear_3]

end ExplicitAbelianVarieties.ThetaHeights
