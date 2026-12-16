module
public import P.ThetaIntegralModels.ThetaFunctionCharts.ToSubmoduleIffAlgebraMap
public import P.ThetaIntegralModels.ThetaFunctionCharts.IsIntegralIdeal

@[expose] public section

noncomputable section

namespace Arithmetic.CharZeroOpensCondition

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem subMemAlgebraMap_2 {A : Type*} [CommRing A] [Algebra B A] (I : Ideal B) (n : ℕ) (x : A)
    (hx : x * x - x ∈ I.map (algebraMap B A)) :
    ∃ x' : A, x' - x ∈ I.map (algebraMap B A) ∧ x' * x' - x' ∈ (I ^ n).map (algebraMap B A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨x, by simp, ?_⟩
    rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
    exact Submodule.mem_top
  have hle : (I ^ n).map (algebraMap B A) ≤ I.map (algebraMap B A) :=
    Ideal.map_mono (Ideal.pow_le_self hn.ne')
  have hkerImpl : ∀ z ∈ RingHom.ker (Ideal.Quotient.factor hle), IsNilpotent z := by
    intro z hz
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_pow]
    exact Ideal.pow_mem_pow hz n
  obtain ⟨e', heImpl, hFormallyEtaleEqHfe⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent _ hkerImpl
    (Ideal.Quotient.mk (I.map (algebraMap B A)) x) ⟨Ideal.Quotient.mk _ x, Ideal.Quotient.factor_mk _ _⟩
    (by rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx)
  obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective e'
  refine ⟨x', ?_, ?_⟩
  · rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at hFormallyEtaleEqHfe
  · rwa [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq] at heImpl

theorem subMemAlgebraMap {A : Type*} [CommRing A] [Algebra B A] (I : Ideal B) (n : ℕ) {x x' : A}
    (hx : x * x - x ∈ (I ^ n).map (algebraMap B A)) (hx' : x' * x' - x' ∈ (I ^ n).map (algebraMap B A))
    (h : x - x' ∈ I.map (algebraMap B A)) : x - x' ∈ (I ^ n).map (algebraMap B A) := by
  rw [← Ideal.Quotient.eq]
  refine eq_of_isNilpotent_sub_of_isIdempotentElem ?_ ?_ ⟨n, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx'
  · rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_pow]
    exact Ideal.pow_mem_pow h n

theorem chartMembership_8 {y : ι → K} (𝔪 : Ideal B) (n : ℕ) (e : ι → K) (he : ∀ c, e c ∈ chartImpl B y c)
    (hi : ∀ c, e c * e c - e c ∈ 𝔪 • (chartImpl B y c).toSubmodule)
    (hc : ∀ c c', e c - e c' ∈ 𝔪 • (chartImpl B y c ⊔ chartImpl B y c').toSubmodule) :
    ∃ e' : ι → K, (∀ c, e' c ∈ chartImpl B y c) ∧ (∀ c, e' c - e c ∈ 𝔪 • (chartImpl B y c).toSubmodule) ∧
      (∀ c, e' c * e' c - e' c ∈ 𝔪 ^ n • (chartImpl B y c).toSubmodule) ∧
      ∀ c c', e' c - e' c' ∈ 𝔪 ^ n • (chartImpl B y c ⊔ chartImpl B y c').toSubmodule := by
  have key : ∀ c, ∃ x : chartImpl B y c, ((x : K) - e c ∈ 𝔪 • (chartImpl B y c).toSubmodule) ∧
      (x : K) * x - x ∈ 𝔪 ^ n • (chartImpl B y c).toSubmodule := by
    intro c
    obtain ⟨x, h1, h2⟩ := subMemAlgebraMap_2 𝔪 n (⟨e c, he c⟩ : chartImpl B y c)
      ((toSubmoduleIffAlgebraMap _ _ _).mp (hi c))
    exact ⟨x, (toSubmoduleIffAlgebraMap _ _ (x - ⟨e c, he c⟩)).mpr h1,
      (toSubmoduleIffAlgebraMap _ _ (x * x - x)).mpr h2⟩
  choose x hx1 hx2 using key
  refine ⟨fun c => x c, fun c => (x c).2, hx1, hx2, fun c c' => ?_⟩
  have mono : ∀ (I : Ideal B) {D D' : Subalgebra B K}, D ≤ D' →
      I • D.toSubmodule ≤ I • D'.toSubmodule := fun I _ _ h => Submodule.smul_mono le_rfl fun _ hz => h hz
  have hl : chartImpl B y c ≤ chartImpl B y c ⊔ chartImpl B y c' := le_sup_left
  have hr : chartImpl B y c' ≤ chartImpl B y c ⊔ chartImpl B y c' := le_sup_right
  let u : ↥(chartImpl B y c ⊔ chartImpl B y c') := ⟨x c, hl (x c).2⟩
  let u' : ↥(chartImpl B y c ⊔ chartImpl B y c') := ⟨x c', hr (x c').2⟩
  have h3 : (x c : K) - x c' = ((x c : K) - e c) - ((x c' : K) - e c') + (e c - e c') := by ring
  have h4 : (u : K) - u' ∈ 𝔪 • (chartImpl B y c ⊔ chartImpl B y c').toSubmodule := by
    show (x c : K) - x c' ∈ _
    rw [h3]
    exact add_mem (sub_mem (mono _ hl (hx1 c)) (mono _ hr (hx1 c'))) (hc c c')
  exact (toSubmoduleIffAlgebraMap _ _ (u - u')).mpr (subMemAlgebraMap 𝔪 n
    ((toSubmoduleIffAlgebraMap _ _ (u * u - u)).mp (mono _ hl (hx2 c)))
    ((toSubmoduleIffAlgebraMap _ _ (u' * u' - u')).mp (mono _ hr (hx2 c')))
    ((toSubmoduleIffAlgebraMap _ _ (u - u')).mp h4))

theorem sMemAdjoin {y : ι → K} {m : ℕ} {s : K} (hs : s ∈ iteratedPreimage B y m) :
    s ∈ Algebra.adjoin B (Set.range y) := by
  obtain ⟨G, -, rfl⟩ := degreeEqTwist.mp hs
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨G, rfl⟩

theorem powMemChart_4 {y : ι → K} {m : ℕ} (I : Ideal B) {s : K} (hs : s ∈ I • iteratedPreimage B y m) (c : ι) :
    s / y c ^ m ∈ I • (chartImpl B y c).toSubmodule := by
  refine Submodule.smul_induction_on hs (fun r hr t ht => ?_) (fun a b ha hb => ?_)
  · rw [smul_div_assoc]
    exact Submodule.smul_mem_smul hr (aevalMemChart ht c)
  · rw [add_div]
    exact add_mem ha hb

theorem mulMemToSubmodule_3 (A : Subalgebra B K) (I : Ideal B) {t x : K} (ht : t ∈ A)
    (hx : x ∈ I • A.toSubmodule) : t * x ∈ I • A.toSubmodule := by
  have hxA : x ∈ A := Submodule.smul_le_right hx
  exact (toSubmoduleIffAlgebraMap A I (⟨t, ht⟩ * ⟨x, hxA⟩)).mpr
    (Ideal.mul_mem_left _ _ ((toSubmoduleIffAlgebraMap A I ⟨x, hxA⟩).mp hx))

theorem algebraMapMembership_58 {A L : Type*} [CommRing A] [CommRing L] [Algebra B A] [Algebra B L]
    (φ : A →ₐ[B] L) (I : Ideal B) {x : A} (hx : x ∈ I.map (algebraMap B A)) :
    φ x ∈ I.map (algebraMap B L) := by
  have := Ideal.mem_map_of_mem (φ : A →+* L) hx
  rwa [Ideal.map_map, AlgHom.comp_algebraMap] at this

theorem zEqZero_13 {A : Type*} [CommRing A] [Algebra B A] {I : Ideal B}
    (hI : ∀ r ∈ I, algebraMap B A r = 0) {z : A} (hz : z ∈ I.map (algebraMap B A)) : z = 0 := by
  have hle : I.map (algebraMap B A) ≤ ⊥ := Ideal.map_le_iff_le_comap.mpr fun r hr => by
    rw [Ideal.mem_comap, Ideal.mem_bot]
    exact hI r hr
  exact Ideal.mem_bot.mp (hle hz)

theorem chartMembership_6 [IsNoetherianRing B] [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (𝔪 : Ideal B)
    [𝔪.IsMaximal] {m : ℕ} (hs : ∀ n, ChartToSubmoduleCondition B y (𝔪 ^ n) m)
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι) (ψ : chartImpl B y c₀ →ₐ[B] B ⧸ 𝔪)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hψ : ∀ a, ψ ⟨y a / y c₀, chartMembership y a c₀⟩ * Ideal.Quotient.mk 𝔪 (s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩) =
      Ideal.Quotient.mk 𝔪 (s ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩))
    (e : ι → K) (he : ∀ c, e c ∈ chartImpl B y c) (hi : ∀ c, e c * e c - e c ∈ 𝔪 • (chartImpl B y c).toSubmodule)
    (hc : ∀ c c', e c - e c' ∈ 𝔪 • (chartImpl B y c ⊔ chartImpl B y c').toSubmodule) (he₀ : ψ ⟨e c₀, he c₀⟩ = 0) (c : ι) :
    e c ∈ 𝔪 • (chartImpl B y c).toSubmodule := by
  classical
  let submoduleSubfield := Algebra.adjoin B (Set.range y)
  have : Nontrivial B := (Ideal.Quotient.mk 𝔪).domain_nontrivial
  have : Algebra.FiniteType B submoduleSubfield :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨(Set.finite_range y).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have : IsNoetherianRing submoduleSubfield := Algebra.FiniteType.isNoetherianRing B submoduleSubfield
  let G : Submodule B submoduleSubfield := (iteratedPreimage B y m).comap submoduleSubfield.val.toLinearMap
  have hGEqMvPolynomial : G.map submoduleSubfield.val.toLinearMap = iteratedPreimage B y m :=
    le_antisymm (Submodule.map_comap_le _ _) fun t ht => ⟨⟨t, sMemAdjoin ht⟩, ht, rfl⟩
  have hSubmoduleIdentity_135 : G.FG := Submodule.fg_of_fg_map_injective submoduleSubfield.val.toLinearMap Subtype.val_injective
    (hGEqMvPolynomial ▸ iteratedPreimage_4 y m)
  obtain ⟨ν, Q, hQ1Impl, hQ2Impl, hPowBound_80⟩ := Arithmetic.MatrixConditionSubmonoidSingleData.sEqZero_3 s G hSubmoduleIdentity_135
  have : Module.Finite B (submoduleSubfield ⧸ Q) := Arithmetic.MatrixConditionSubmonoidSingleData.isIntegralIdeal_2 s hQ1Impl
  let φ : G →ₗ[B] submoduleSubfield ⧸ Q := (Ideal.Quotient.mkₐ B Q).toLinearMap ∘ₗ G.subtype
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (hPowBound_80 _ x.2 (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  obtain ⟨n₀, hn₀⟩ := Arithmetic.MatrixConditionSubmonoidSingleData.bMemSubmodule_2 φ hφ 𝔪
  obtain ⟨n, hn⟩ : ∃ n, n = n₀ + 1 := ⟨_, rfl⟩
  have hn1 : n ≠ 0 := by omega
  obtain ⟨e', cardInProof_134, hChartMembership_4, hHeIdentity_2, hScEqBy_8⟩ := chartMembership_8 𝔪 n e he hi hc
  obtain ⟨b, hb, hbt⟩ := hs n (fun c' => e' c' * (y c / y c') ^ m)
    (fun c' => Subalgebra.mul_mem _ (cardInProof_134 c') (Subalgebra.pow_mem _ (chartMembership y c c') m))
    (fun c₁ c₂ => by
      have h1 := hy c₁
      have h2 := hy c₂
      have hk : (y c₂ / y c₁) ^ m * (y c / y c₂) ^ m = (y c / y c₁) ^ m := by
        rw [← mul_pow]
        congr 1
        field_simp
      have heq : e' c₁ * (y c / y c₁) ^ m - (y c₂ / y c₁) ^ m * (e' c₂ * (y c / y c₂) ^ m) =
          (y c / y c₁) ^ m * (e' c₁ - e' c₂) := by
        linear_combination (-e' c₂) * hk
      rw [heq]
      exact mulMemToSubmodule_3 _ _
        ((le_sup_left : chartImpl B y c₁ ≤ _) (Subalgebra.pow_mem _ (chartMembership y c c₁) m)) (hScEqBy_8 c₁ c₂))
  let submonoidInProof_10 : Ideal submoduleSubfield := Q ⊔ (𝔪 ^ n).map (algebraMap B submoduleSubfield)
  have hIdealIdentity_72 : ∀ a ∈ submonoidInProof_10, ((Ideal.Quotient.mkₐ B 𝔪).comp s) a = 0 := by
    intro a ha
    obtain ⟨q, hq, x, hx, rfl⟩ := Submodule.mem_sup.mp ha
    have hsx : s x ∈ 𝔪 := by
      have := algebraMapMembership_58 s (𝔪 ^ n) hx
      rw [Algebra.algebraMap_self, Ideal.map_id] at this
      exact Ideal.pow_le_self hn1 this
    rw [AlgHom.comp_apply, map_add, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.add_mem _ (by rw [RingHom.mem_ker.mp (hQ2Impl hq)]; exact Ideal.zero_mem _) hsx
  let σ : submoduleSubfield ⧸ submonoidInProof_10 →ₐ[B] B ⧸ 𝔪 := Ideal.Quotient.liftₐ submonoidInProof_10 ((Ideal.Quotient.mkₐ B 𝔪).comp s) hIdealIdentity_72
  have hσ : ∀ a, σ (Ideal.Quotient.mk submonoidInProof_10 a) = Ideal.Quotient.mk 𝔪 (s a) := fun a => rfl
  have hnil : ∀ z, σ z = 0 → IsNilpotent z := by
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hσ, Ideal.Quotient.eq_zero_iff_mem] at hz
    have ha : a ∈ RingHom.ker s ⊔ 𝔪.map (algebraMap B submoduleSubfield) := by
      have : a = (a - algebraMap B submoduleSubfield (s a)) + algebraMap B submoduleSubfield (s a) := by ring
      rw [this]
      refine Submodule.add_mem_sup ?_ (Ideal.mem_map_of_mem _ hz)
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    refine ⟨ν + n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    refine (sup_le_sup hQ1Impl (Ideal.map_pow _ _ _).ge) (Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow ha _))
  have hL0Impl : ∀ z ∈ (𝔪 ^ n).map (algebraMap B (submoduleSubfield ⧸ submonoidInProof_10)), z = 0 := fun z hz =>
    zEqZero_13 (fun r hr => by
      rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr)) hz
  let y₀ : submoduleSubfield := ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩
  have hIsUnitIdentity_29 : IsUnit (submoduleSubfield.val y₀) := (hy c₀).isUnit
  have hNeInProof : Ideal.Quotient.mk 𝔪 (s y₀) ≠ 0 := fun h => h₀ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hIsUnitEqBy_9 : IsUnit (Ideal.Quotient.mkₐ B submonoidInProof_10 y₀) := by
    obtain ⟨v, hvImpl⟩ := Ideal.Quotient.exists_inv hNeInProof
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
    have h1 : IsNilpotent (1 - Ideal.Quotient.mk submonoidInProof_10 y₀ * algebraMap B (submoduleSubfield ⧸ submonoidInProof_10) w) := by
      refine hnil _ ?_
      rw [map_sub, map_one, map_mul, hσ, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, hvImpl, sub_self]
    have h2 : IsUnit (Ideal.Quotient.mk submonoidInProof_10 y₀ * algebraMap B (submoduleSubfield ⧸ submonoidInProof_10) w) := by
      have := h1.isUnit_sub_one.neg
      rwa [neg_sub, sub_sub_cancel] at this
    exact isUnit_of_mul_isUnit_left h2
  let S := Localization.Away y₀
  let submoduleZMod_8 : S →ₐ[B] K := IsLocalization.Away.liftAlgHom y₀ hIsUnitIdentity_29
  have hAlgebraMapEqIsLocalization_5 : ∀ a : submoduleSubfield, submoduleZMod_8 (algebraMap submoduleSubfield S a) = a := fun a => IsLocalization.Away.lift_eq y₀ hIsUnitIdentity_29 a
  have hfK : Function.Injective submoduleZMod_8 := by
    refine (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers y₀) (submoduleZMod_8 : S →+* K)).mpr
      fun a a' => ⟨fun h => by rw [h], fun h => ?_⟩
    change submoduleZMod_8 (algebraMap submoduleSubfield S a) = submoduleZMod_8 (algebraMap submoduleSubfield S a') at h
    rw [hAlgebraMapEqIsLocalization_5, hAlgebraMapEqIsLocalization_5] at h
    rw [Subtype.ext h]
  have hIsLocalizationIdentity_7 : submoduleZMod_8 (IsLocalization.Away.invSelf y₀) = (y c₀)⁻¹ := by
    have := congrArg submoduleZMod_8 (IsLocalization.Away.mul_invSelf (S := S) y₀)
    rw [map_mul, map_one, hAlgebraMapEqIsLocalization_5] at this
    exact eq_inv_of_mul_eq_one_right this
  have hle : chartImpl B y c₀ ≤ submoduleZMod_8.range := Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    refine ⟨algebraMap submoduleSubfield S ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * IsLocalization.Away.invSelf y₀, ?_⟩
    change submoduleZMod_8 (algebraMap submoduleSubfield S ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * IsLocalization.Away.invSelf y₀) =
      y a / y c₀
    rw [map_mul, hAlgebraMapEqIsLocalization_5, hIsLocalizationIdentity_7, div_eq_mul_inv])
  let hMap_300 : S →ₐ[B] submoduleSubfield ⧸ submonoidInProof_10 := IsLocalization.Away.liftAlgHom y₀ hIsUnitEqBy_9
  have hAlgebraMapEqIdeal_2 : ∀ a : submoduleSubfield, hMap_300 (algebraMap submoduleSubfield S a) = Ideal.Quotient.mk submonoidInProof_10 a := fun a =>
    IsLocalization.Away.lift_eq y₀ hIsUnitEqBy_9 a
  let ρ : chartImpl B y c₀ →ₐ[B] submoduleSubfield ⧸ submonoidInProof_10 :=
    hMap_300.comp ((AlgEquiv.ofInjective submoduleZMod_8 hfK).symm.toAlgHom.comp (Subalgebra.inclusion hle))
  have hρ : ∀ (t : chartImpl B y c₀) (a : submoduleSubfield) (k : ℕ), (t : K) * y c₀ ^ k = a →
      ρ t * Ideal.Quotient.mk submonoidInProof_10 y₀ ^ k = Ideal.Quotient.mk submonoidInProof_10 a := by
    intro t a k h
    have hfz : submoduleZMod_8 ((AlgEquiv.ofInjective submoduleZMod_8 hfK).symm (Subalgebra.inclusion hle t)) = t := by
      have := congrArg Subtype.val
        ((AlgEquiv.ofInjective submoduleZMod_8 hfK).apply_symm_apply (Subalgebra.inclusion hle t))
      rwa [AlgEquiv.ofInjective_apply] at this
    have h2 : (AlgEquiv.ofInjective submoduleZMod_8 hfK).symm (Subalgebra.inclusion hle t) * algebraMap submoduleSubfield S y₀ ^ k =
        algebraMap submoduleSubfield S a := hfK (by rw [map_mul, map_pow, hAlgebraMapEqIsLocalization_5, hAlgebraMapEqIsLocalization_5, hfz]; exact h)
    have h3 := congrArg hMap_300 h2
    rw [map_mul, map_pow, hAlgebraMapEqIdeal_2, hAlgebraMapEqIdeal_2] at h3
    exact h3
  have hP2 : ∀ t : chartImpl B y c₀, σ (ρ t) = ψ t := by
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have h1 := hρ ⟨y a / y c₀, chartMembership y a c₀⟩ ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ 1
        (by rw [pow_one]; exact div_mul_cancel₀ _ (hy c₀))
      have h2 := congrArg σ h1
      rw [map_mul, map_pow, pow_one, hσ, hσ] at h2
      exact mul_right_cancel₀ hNeInProof (h2.trans (hψ a).symm)
    | algebraMap r =>
      show σ (ρ (algebraMap B _ r)) = ψ (algebraMap B _ r)
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    | add x x' hx hx' ihx hxIhx =>
      show σ (ρ (⟨x, hx⟩ + ⟨x', hx'⟩)) = ψ (⟨x, hx⟩ + ⟨x', hx'⟩)
      rw [map_add, map_add, map_add, ihx, hxIhx]
    | mul x x' hx hx' ihx hxIhx =>
      show σ (ρ (⟨x, hx⟩ * ⟨x', hx'⟩)) = ψ (⟨x, hx⟩ * ⟨x', hx'⟩)
      rw [map_mul, map_mul, map_mul, ihx, hxIhx]
  let E : chartImpl B y c₀ := ⟨e' c₀, cardInProof_134 c₀⟩
  have hE : ρ E = 0 := by
    refine IsIdempotentElem.eq_zero_of_isNilpotent ?_ (hnil _ ?_)
    · rw [IsIdempotentElem, ← sub_eq_zero, ← map_mul, ← map_sub]
      exact hL0Impl _ (algebraMapMembership_58 ρ _ ((toSubmoduleIffAlgebraMap _ _ (E * E - E)).mp (hHeIdentity_2 c₀)))
    · have h1 : ψ E = ψ ⟨e c₀, he c₀⟩ + ψ (E - ⟨e c₀, he c₀⟩) := by
        rw [← map_add]
        congr 1
        abel
      rw [hP2, h1, he₀, zero_add]
      exact zEqZero_13 (fun r hr => by
          rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
          exact hr)
        (algebraMapMembership_58 ψ 𝔪 ((toSubmoduleIffAlgebraMap _ _ (E - ⟨e c₀, he c₀⟩)).mp (hChartMembership_4 c₀)))
  have hSubmoduleSubfieldIdentity_11 : b ∈ submoduleSubfield := sMemAdjoin hb
  let T : chartImpl B y c₀ := ⟨b / y c₀ ^ m, aevalMemChart hb c₀⟩
  let submoduleZMod_30 : chartImpl B y c₀ := E * ⟨(y c / y c₀) ^ m, Subalgebra.pow_mem _ (chartMembership y c c₀) m⟩
  have hT : ρ T = 0 := by
    have h1 : T - submoduleZMod_30 ∈ (𝔪 ^ n).map (algebraMap B (chartImpl B y c₀)) :=
      (toSubmoduleIffAlgebraMap _ _ (T - submoduleZMod_30)).mp (hbt c₀)
    have h2 := hL0Impl _ (algebraMapMembership_58 ρ _ h1)
    rwa [map_sub, map_mul, hE, zero_mul, sub_zero] at h2
  have hbL : Ideal.Quotient.mk submonoidInProof_10 ⟨b, hSubmoduleSubfieldIdentity_11⟩ = 0 := by
    rw [← hρ T ⟨b, hSubmoduleSubfieldIdentity_11⟩ m (div_mul_cancel₀ _ (pow_ne_zero _ (hy c₀))), hT, zero_mul]
  have hSubmoduleSubfieldEqIdeal : (⟨b, hSubmoduleSubfieldIdentity_11⟩ : submoduleSubfield) ∈ submonoidInProof_10 := Ideal.Quotient.eq_zero_iff_mem.mp hbL
  have hbG : (⟨b, hSubmoduleSubfieldIdentity_11⟩ : submoduleSubfield) ∈ G := hb
  have startInProof : φ ⟨⟨b, hSubmoduleSubfieldIdentity_11⟩, hbG⟩ ∈ 𝔪 ^ n₀ • (⊤ : Submodule B (submoduleSubfield ⧸ Q)) := by
    obtain ⟨q, hq, x, hx, evalDerivative_2⟩ := Submodule.mem_sup.mp hSubmoduleSubfieldEqIdeal
    have hx' : x ∈ 𝔪 ^ n • (⊤ : Submodule B submoduleSubfield) := by
      rw [Ideal.smul_top_eq_map]
      exact hx
    have h1 : φ ⟨⟨b, hSubmoduleSubfieldIdentity_11⟩, hbG⟩ = (Ideal.Quotient.mkₐ B Q).toLinearMap x := by
      change Ideal.Quotient.mk Q (⟨b, hSubmoduleSubfieldIdentity_11⟩ : submoduleSubfield) = Ideal.Quotient.mk Q x
      rw [← evalDerivative_2, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hq, zero_add]
    rw [h1]
    have h2 := Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ B Q).toLinearMap) hx'
    rw [Submodule.map_smul''] at h2
    exact Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) le_top h2
  have hbmImpl : b ∈ 𝔪 • iteratedPreimage B y m := by
    have h1 := Submodule.mem_map_of_mem (f := submoduleSubfield.val.toLinearMap ∘ₗ G.subtype) (hn₀ _ startInProof)
    rw [Submodule.map_smul''] at h1
    refine Submodule.smul_mono le_rfl ?_ h1
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have htc : e' c * (y c / y c) ^ m = e' c := by rw [div_self (hy c), one_pow, mul_one]
  have hbc : b / y c ^ m - e' c ∈ 𝔪 • (chartImpl B y c).toSubmodule := by
    have h1 := hbt c
    simp only [htc] at h1
    exact Submodule.smul_mono (Ideal.pow_le_self hn1) le_rfl h1
  have heq : e c = b / y c ^ m - (b / y c ^ m - e' c) - (e' c - e c) := by ring
  rw [heq]
  exact sub_mem (sub_mem (powMemChart_4 𝔪 hbmImpl c) hbc) (hChartMembership_4 c)

end Arithmetic.CharZeroOpensCondition
