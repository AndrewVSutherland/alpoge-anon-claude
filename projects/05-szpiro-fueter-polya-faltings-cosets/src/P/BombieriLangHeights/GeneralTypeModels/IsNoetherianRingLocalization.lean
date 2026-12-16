module
public import P.BombieriLangHeights.GeneralTypeModels.ArithmeticConditionCondition
import Mathlib

@[expose] public section

noncomputable section

namespace Arithmetic.V.SchemeSetting

open MvPolynomial IsLocalRing KaehlerDifferential TensorProduct

private theorem matrixNeZero_63 {F : Type} [Field F] {N r : ℕ}
    (u : Fin r → Fin N → F) (hu : LinearIndependent F u) :
    ∃ e : Fin r ↪ Fin N, (Matrix.of fun i j ↦ u i (e j)).det ≠ 0 := by
  classical
  let M : Matrix (Fin r) (Fin N) F := Matrix.of u
  have hrank : Module.finrank F (Submodule.span F (Set.range M.col)) = r := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row]
    convert finrank_span_eq_card hu using 1
    · rfl
    · simp
  have htop : Submodule.span F (Set.range M.col) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
  obtain ⟨κ, c, hc, hspanImpl, hli⟩ := exists_linearIndependent' F M.col
  have : Finite κ := Finite.of_injective c hc
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = r := by
    rw [← finrank_span_eq_card hli, hspanImpl, htop, finrank_top, Module.finrank_fin_fun]
  let σ : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨c ∘ σ, hc.comp σ.injective⟩, fun h ↦ ?_⟩
  have linearIndependentInProof_54 : LinearIndependent F (Matrix.transpose (Matrix.of fun i j ↦ u i (c (σ j)))).row := by
    have : (Matrix.transpose (Matrix.of fun i j ↦ u i (c (σ j)))).row = (M.col ∘ c) ∘ σ := by
      funext j i
      rfl
    rw [this]
    exact hli.comp σ σ.injective
  have hunit :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp linearIndependentInProof_54)
  rw [Matrix.det_transpose] at hunit
  exact hunit.ne_zero h

section atPrime_3

variable {k K : Type} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K} {N : ℕ}
  (a : Fin N → A) (m : Ideal A) [m.IsMaximal]

private abbrev mvPolynomialResidueField : MvPolynomial (Fin N) k →ₐ[k] m.ResidueField :=
  (IsScalarTower.toAlgHom k A m.ResidueField).comp (aeval a)

private def residueFieldInProof_7 (f : MvPolynomial (Fin N) k) : Fin N → m.ResidueField :=
  fun i ↦ mvPolynomialResidueField a m (pderiv i f)

private theorem aevalIff_73 {f : MvPolynomial (Fin N) k} :
    mvPolynomialResidueField a m f = 0 ↔ aeval a f ∈ m :=
  Ideal.algebraMap_residueField_eq_zero

private theorem surjectiveGtMvPolynomial (ha : Algebra.adjoin k (Set.range a) = ⊤) :
    Function.Surjective (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) := by
  rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, ha]

private theorem surjectiveInProof_49 (ha : Algebra.adjoin k (Set.range a) = ⊤) :
    Function.Surjective (mvPolynomialResidueField a m) :=
  m.algebraMap_residueField_surjective.comp (surjectiveGtMvPolynomial a ha)

private theorem residueFieldIdentity_7 (f g : MvPolynomial (Fin N) k) :
    residueFieldInProof_7 a m (f + g) = residueFieldInProof_7 a m f + residueFieldInProof_7 a m g := by
  funext i
  simp [residueFieldInProof_7]

private theorem residueFieldIdentity_6 (f g : MvPolynomial (Fin N) k) :
    residueFieldInProof_7 a m (f - g) = residueFieldInProof_7 a m f - residueFieldInProof_7 a m g := by
  funext i
  simp [residueFieldInProof_7]

private theorem residueFieldIdentity {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin N) k) :
    residueFieldInProof_7 a m (∑ x ∈ s, f x) = ∑ x ∈ s, residueFieldInProof_7 a m (f x) := by
  funext i
  simp [residueFieldInProof_7, map_sum, Finset.sum_apply]

private theorem residueFieldIdentity_4 (f g : MvPolynomial (Fin N) k) :
    residueFieldInProof_7 a m (f * g) =
      mvPolynomialResidueField a m f • residueFieldInProof_7 a m g + mvPolynomialResidueField a m g • residueFieldInProof_7 a m f := by
  funext i
  simp only [residueFieldInProof_7, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Pi.add_apply,
    Pi.smul_apply]

private theorem residueFieldIdentity_8 {f : MvPolynomial (Fin N) k} (hf : mvPolynomialResidueField a m f = 0)
    (g : MvPolynomial (Fin N) k) :
    residueFieldInProof_7 a m (g * f) = mvPolynomialResidueField a m g • residueFieldInProof_7 a m f := by
  rw [residueFieldIdentity_4, hf, zero_smul, add_zero]

private theorem residueFieldEqZero_3 {h : MvPolynomial (Fin N) k}
    (hh : h ∈ Ideal.comap (aeval a) m ^ 2) : residueFieldInProof_7 a m h = 0 := by
  rw [pow_two] at hh
  refine Submodule.mul_induction_on hh (fun x hx y hy ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [residueFieldIdentity_4, (aevalIff_73 a m).mpr hx, (aevalIff_73 a m).mpr hy,
      zero_smul, zero_smul, add_zero]
  · rw [residueFieldIdentity_7, hx, hy, add_zero]

private theorem residueFieldMemSubmodule (ha : Algebra.adjoin k (Set.range a) = ⊤)
    {f : MvPolynomial (Fin N) k} (rEqZero : mvPolynomialResidueField a m f = 0)
    (h2 : algebraMap A (Localization.AtPrime m) (aeval a f) ∈
      maximalIdeal (Localization.AtPrime m) ^ 2) :
    residueFieldInProof_7 a m f ∈ Submodule.span m.ResidueField
      (residueFieldInProof_7 a m '' (RingHom.ker (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) : Set _)) := by
  have hsurj := surjectiveGtMvPolynomial a ha
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow] at h2
  obtain ⟨⟨⟨y, hy⟩, ⟨s, hs⟩⟩, hysImpl⟩ :=
    (IsLocalization.mem_map_algebraMap_iff m.primeCompl (Localization.AtPrime m)).mp h2
  simp only at hysImpl
  rw [← map_mul] at hysImpl
  have hIsLocalizationIdentity_4 := IsLocalization.injective (Localization.AtPrime m)
    (Ideal.primeCompl_le_nonZeroDivisors m) hysImpl
  obtain ⟨S, rfl⟩ := hsurj s
  have hmapImpl : m ^ 2 = (Ideal.comap (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) m ^ 2).map
      (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) := by
    rw [Ideal.map_pow, Ideal.map_comap_of_surjective _ hsurj]
  rw [hmapImpl] at hy
  obtain ⟨h, hh, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hy
  have hI : f * S - h ∈ RingHom.ker (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) := by
    rw [RingHom.mem_ker, map_sub, map_mul, hIsLocalizationIdentity_4, sub_self]
  have hmem : residueFieldInProof_7 a m (f * S - h) ∈ Submodule.span m.ResidueField
      (residueFieldInProof_7 a m '' (RingHom.ker (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) : Set _)) :=
    Submodule.subset_span ⟨_, hI, rfl⟩
  rw [residueFieldIdentity_6, residueFieldIdentity_4, residueFieldEqZero_3 a m hh, rEqZero, zero_smul,
    zero_add, sub_zero] at hmem
  have hS : mvPolynomialResidueField a m S ≠ 0 := fun e ↦ hs ((aevalIff_73 a m).mp e)
  exact (Submodule.smul_mem_iff _ hS).mp hmem

variable [CharZero k]

private theorem residueFieldIdentity_3 (ha : Algebra.adjoin k (Set.range a) = ⊤)
    (v : Fin N → m.ResidueField) :
    ∃ f, mvPolynomialResidueField a m f = 0 ∧ residueFieldInProof_7 a m f = v := by
  have hsurj := surjectiveInProof_49 a m ha
  let _ : Algebra (MvPolynomial (Fin N) k) m.ResidueField := (mvPolynomialResidueField a m).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin N) k) m.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((mvPolynomialResidueField a m).commutes r).symm
  have : Algebra.FiniteType k m.ResidueField :=
    Algebra.FiniteType.of_surjective (mvPolynomialResidueField a m) hsurj
  have : Module.Finite k m.ResidueField := finite_of_finite_type_of_isJacobsonRing k _
  have : Algebra.IsSeparable k m.ResidueField := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyUnramified k m.ResidueField :=
    Algebra.FormallyUnramified.of_isSeparable k _
  have hex := exact_kerCotangentToTensor_mapBaseChange k (MvPolynomial (Fin N) k)
    m.ResidueField hsurj
  obtain ⟨c, hc⟩ := (hex (∑ j, v j • ((1 : m.ResidueField) ⊗ₜ D k _ (X j)))).mp
    (Subsingleton.elim _ _)
  obtain ⟨⟨f, hf⟩, rfl⟩ := Ideal.toCotangent_surjective _ c
  rw [kerCotangentToTensor_toCotangent] at hc
  refine ⟨f, hf, funext fun i ↦ ?_⟩
  let δ : Derivation k (MvPolynomial (Fin N) k) m.ResidueField :=
    (Algebra.linearMap (MvPolynomial (Fin N) k) m.ResidueField).compDer (pderiv i)
  have h := congrArg (δ.liftKaehlerDifferential.liftBaseChange m.ResidueField) hc
  simp only [LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.coe_comp, LinearMap.coe_comp, LinearMap.coe_restrictScalars, Derivation.coeFn_coe,
    Function.comp_apply, Algebra.linearMap_apply, smul_eq_mul, one_mul, map_sum, map_smul,
    pderiv_X, Pi.single_apply, MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, δ] at h
  exact h


set_option maxHeartbeats 1600000 in
private theorem nLeFinrank_2 (ha : Algebra.adjoin k (Set.range a) = ⊤)
    [IsNoetherianRing (Localization.AtPrime m)] :
    N ≤ Module.finrank m.ResidueField (Submodule.span m.ResidueField
      (residueFieldInProof_7 a m '' (RingHom.ker (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) : Set _))) +
      Module.finrank m.ResidueField (CotangentSpace (Localization.AtPrime m)) := by
  classical
  generalize hD : Submodule.span m.ResidueField
    (residueFieldInProof_7 a m '' (RingHom.ker (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) : Set _)) = D
  obtain ⟨E, hE⟩ := Submodule.exists_isCompl D
  have hdim : Module.finrank m.ResidueField D + Module.finrank m.ResidueField E = N := by
    rw [Submodule.finrank_add_eq_of_isCompl hE, Module.finrank_fin_fun]
  generalize hr : Module.finrank m.ResidueField E = r at hdim
  let b : Module.Basis (Fin r) m.ResidueField E :=
    (Module.finBasis m.ResidueField E).reindex (finCongr hr)
  choose f rEqZero hf using fun i ↦ residueFieldIdentity_3 a m ha (b i : Fin N → m.ResidueField)
  have hmax : ∀ g : MvPolynomial (Fin N) k, mvPolynomialResidueField a m g = 0 →
      algebraMap A (Localization.AtPrime m) (aeval a g) ∈ maximalIdeal (Localization.AtPrime m) :=
    fun g hg ↦ (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime m) m _).mpr
      ((aevalIff_73 a m).mp hg)
  let w : _ → CotangentSpace (Localization.AtPrime m) := fun i ↦
    (maximalIdeal (Localization.AtPrime m)).toCotangent ⟨_, hmax (f i) (rEqZero i)⟩
  have hinj : Function.Injective (Fintype.linearCombination m.ResidueField w) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    rw [Fintype.linearCombination_apply] at hc
    choose C hC using fun i ↦ surjectiveInProof_49 a m ha (c i)
    obtain ⟨g, hg⟩ : ∃ g, g = ∑ i, C i * f i := ⟨_, rfl⟩
    have hg0 : mvPolynomialResidueField a m g = 0 := by
      rw [hg, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [map_mul, rEqZero, mul_zero]
    have hw : (maximalIdeal (Localization.AtPrime m)).toCotangent ⟨_, hmax g hg0⟩ =
        ∑ i, c i • w i := by
      have : (⟨_, hmax g hg0⟩ : maximalIdeal (Localization.AtPrime m)) =
          ∑ i, algebraMap A (Localization.AtPrime m) (aeval a (C i)) • ⟨_, hmax (f i) (rEqZero i)⟩ := by
        ext
        simp [hg, map_sum, map_mul]
      rw [this, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, ← hC i, ← algebraMap_smul m.ResidueField]
      congr 1
    have hsq : algebraMap A (Localization.AtPrime m) (aeval a g) ∈
        maximalIdeal (Localization.AtPrime m) ^ 2 :=
      (Ideal.toCotangent_eq_zero (maximalIdeal _) ⟨_, hmax g hg0⟩).mp (by rw [hw]; exact hc)
    have hCastSuccIdentity := residueFieldMemSubmodule a m ha hg0 hsq
    have hsum : residueFieldInProof_7 a m g = ((∑ i, c i • b i : E) : Fin N → m.ResidueField) := by
      rw [hg, residueFieldIdentity, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Submodule.coe_smul, ← hf i, ← hC i]
      exact residueFieldIdentity_8 a m (rEqZero i) (C i)
    have h0 : (∑ i, c i • b i : E) = 0 := by
      have hValuationIff_2 : ((∑ i, c i • b i : E) : Fin N → m.ResidueField) ∈ D := by
        rw [← hsum, ← hD]
        exact hCastSuccIdentity
      exact Subtype.ext (Submodule.disjoint_def.mp hE.disjoint _ hValuationIff_2 (∑ i, c i • b i : E).2)
    funext i
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c h0 i
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at this
  omega

end atPrime_3

private theorem finrankLeN_4 {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {A : Subalgebra k K} (hK : ringKrullDim A ≤ n) (m : Ideal A) [m.IsMaximal]
    (hreg : IsRegularLocalRing (Localization.AtPrime m)) :
    Module.finrank m.ResidueField (CotangentSpace (Localization.AtPrime m)) ≤ n := by
  have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace _).mp hreg
  have h2 : ringKrullDim (Localization.AtPrime m) ≤ ringKrullDim A := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)]
    exact Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsMaximal.ne_top inferInstance)
  have h3 : ((Module.finrank m.ResidueField (CotangentSpace (Localization.AtPrime m)) : ℕ) :
      WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := h1 ▸ h2.trans hK
  exact_mod_cast h3

private theorem finiteTypeUniv {k K : Type} [Field k] [Field K] [Algebra k K] {N : ℕ}
    {A : Subalgebra k K} (a : Fin N → A) (ha : Algebra.adjoin k (Set.range a) = ⊤) : A.FG := by
  classical
  have : Algebra.FiniteType k A := ⟨⟨Finset.univ.image a, by simpa using ha⟩⟩
  exact Subalgebra.fg_iff_finiteType A |>.mpr this

theorem isNoetherianRingLocalization : ArithmeticSchemeSettingCondition_15 := by
  intro hK k K _ _ _ _ n N A a ha htrImpl _ m _ hreg
  classical
  have hdim := finrankLeN_4 (hK k K n A (finiteTypeUniv a ha) htrImpl) m hreg
  have : IsNoetherianRing (Localization.AtPrime m) := hreg.toIsNoetherian
  have hQ := nLeFinrank_2 a m ha
  set D := Submodule.span m.ResidueField
    (residueFieldInProof_7 a m '' (RingHom.ker (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) : Set _)) with hD
  obtain ⟨T, hTsub, hIdealEqTop_3, hLinearIndependentIdentity_3⟩ := exists_linearIndependent m.ResidueField
    (residueFieldInProof_7 a m '' (RingHom.ker (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) : Set _))
  have : Fintype T := hLinearIndependentIdentity_3.setFinite.fintype
  have hcard : Module.finrank m.ResidueField D = Fintype.card T := by
    rw [hD, ← hIdealEqTop_3, finrank_span_set_eq_card hLinearIndependentIdentity_3, Set.toFinset_card]
  let ι : Fin (N - n) ↪ T :=
    (Fin.castLEEmb (by omega : N - n ≤ Fintype.card T)).trans (Fintype.equivFin T).symm.toEmbedding
  have mulLeAdd : ∀ i, ∃ g ∈ RingHom.ker (aeval a : MvPolynomial (Fin N) k →ₐ[k] A),
      residueFieldInProof_7 a m g = (ι i : Fin N → m.ResidueField) := fun i ↦ hTsub (ι i).2
  choose g hgIImpl hg using mulLeAdd
  obtain ⟨e, he⟩ := matrixNeZero_63
    (fun i ↦ ((ι i : T) : Fin N → m.ResidueField)) (hLinearIndependentIdentity_3.comp ι ι.injective)
  refine ⟨g, e, fun i ↦ hgIImpl i, fun hdetImpl ↦ he ?_⟩
  have h0 := (aevalIff_73 a m).mpr hdetImpl
  rw [AlgHom.map_det] at h0
  convert h0 using 2
  ext i j
  simp [← hg i, residueFieldInProof_7]

end Arithmetic.V.SchemeSetting
