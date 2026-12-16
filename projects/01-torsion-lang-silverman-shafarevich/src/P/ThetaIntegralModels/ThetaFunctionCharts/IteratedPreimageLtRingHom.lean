module
public import P.ThetaIntegralModels.ThetaFunctionCharts.ConeToCommRing
public import P.ThetaIntegralModels.ThetaFunctionCharts.RingHomKer
public import P.ThetaIntegralModels.ThetaFunctionCharts.ExistsLinearIndependent

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Arithmetic.CharZeroOpensCondition

variable {R K ι ν κ θ : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}

theorem finrankIdentity_26 (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) (y : ι → K) (m : ℕ) :
    Module.finrank (localizationAwayMap K h) (iteratedPreimage (localizationAwayMap K h) y m) = Module.finrank R (iteratedPreimage R y m) := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R K) hinj
  have : IsLocalization.Away h (localizationAwayMap K h) := isLocalizationAway hinj hh
  have hp : Submonoid.powers h ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors hh
  rw [IsLocalization.finrank_eq (localizationAwayMap K h) (Submonoid.powers h) hp]
  let f : iteratedPreimage R y m →ₗ[R] iteratedPreimage (localizationAwayMap K h) y m :=
    { toFun := fun t => ⟨t, tMemIteratedPreimage (B' := localizationAwayMap K h) y m t.2⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have hf : IsLocalizedModule (Submonoid.powers h) f :=
    { map_units := fun v => by
        obtain ⟨w, hw⟩ := (IsLocalization.map_units (localizationAwayMap K h) v).exists_left_inv
        rw [Module.End.isUnit_iff]
        refine ⟨fun a b hab => ?_, fun b => ⟨w • b, ?_⟩⟩
        · have e := congrArg (w • ·) hab
          simp only [Module.algebraMap_end_apply, ← algebraMap_smul (localizationAwayMap K h) (v : R), smul_smul, hw,
            one_smul] at e
          exact e
        · simp only [Module.algebraMap_end_apply, ← algebraMap_smul (localizationAwayMap K h) (v : R), smul_smul,
            mul_comm _ w, hw, one_smul]
      surj := fun t => by
        obtain ⟨s, hs, hst⟩ := iteratedPreimageMembership (Submonoid.powers h) y m t.2
        exact ⟨(⟨_, hst⟩, ⟨s, hs⟩), Subtype.ext rfl⟩
      exists_of_eq := fun {a b} hab => ⟨1, by
        have e : (a : K) = b := congrArg (fun z : iteratedPreimage (localizationAwayMap K h) y m => (z : K)) hab
        rw [one_smul, one_smul]
        exact Subtype.ext e⟩ }
  exact IsLocalizedModule.finrank_eq (Submonoid.powers h) f hp

theorem finrankPos_7 [Finite ι] (hinj : Function.Injective (algebraMap R K)) {y : ι → K} (c : ι) (hc : y c ≠ 0)
    (m : ℕ) : 0 < Module.finrank R (iteratedPreimage R y m) := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R K) hinj
  have : Module.IsTorsionFree R K := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : Module.Finite R (iteratedPreimage R y m) := Module.Finite.iff_fg.2 (iteratedPreimage_4 y m)
  rw [Module.finrank_pos_iff_exists_ne_zero]
  exact ⟨⟨y c ^ m, powMemIteratedPreimage y c m⟩, fun h0 => pow_ne_zero m hc (congrArg Subtype.val h0)⟩

theorem algebraMapIdentity_112 {A : Type} [Field A] {y : ι → K} (hy : ∀ a, y a ≠ 0) (x : R →+* A)
    (s : Algebra.adjoin R (Set.range y) →ₐ[R] R) (c : ι) (hc : x (s ⟨y c, Algebra.subset_adjoin ⟨c, rfl⟩⟩) ≠ 0) :
    ∃ e : chartImpl R y c →+* A, ∀ b, e (algebraMap _ _ b) = x b := by
  classical
  let u : Algebra.adjoin R (Set.range y) := ⟨y c, Algebra.subset_adjoin ⟨c, rfl⟩⟩
  have hθ : ∀ v : Submonoid.powers u, IsUnit ((Algebra.adjoin R (Set.range y)).val (v : _)) := by
    rintro ⟨_, n, rfl⟩
    simp [u, hy c]
  have hχ : ∀ v : Submonoid.powers u, IsUnit ((x.comp (s : Algebra.adjoin R (Set.range y) →+* R)) (v : _)) := by
    rintro ⟨_, n, rfl⟩
    simp only [RingHom.comp_apply, map_pow]
    exact (isUnit_iff_ne_zero.2 hc).pow n
  let u₁ : Submonoid.powers u := ⟨u, 1, pow_one u⟩
  let θ : Localization.Away u →ₐ[R] K := IsLocalization.liftAlgHom hθ
  let χ : Localization.Away u →+* A := IsLocalization.lift hχ
  have hAdjoinRange_3 : ∀ (a : Algebra.adjoin R (Set.range y)) (v : Submonoid.powers u),
      θ (IsLocalization.mk' (Localization.Away u) a v) = (a : K) / ((v : Algebra.adjoin R (Set.range y)) : K) := by
    intro a v
    have hvImpl : ((v : Algebra.adjoin R (Set.range y)) : K) ≠ 0 := (hθ v).ne_zero
    rw [eq_div_iff hvImpl]
    have := (IsLocalization.lift_mk'_spec (S := Localization.Away u)
      (g := ((Algebra.adjoin R (Set.range y)).val : _ →+* K)) hθ a
      (θ (IsLocalization.mk' (Localization.Away u) a v)) v).1 rfl
    simpa [mul_comm] using this.symm
  have hinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, v⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) z
    rw [hAdjoinRange_3, div_eq_zero_iff] at hz
    rcases hz with hz | hz
    · have : a = 0 := Subtype.ext hz
      simp [this]
    · exact absurd hz (hθ v).ne_zero
  have hle : chartImpl R y c ≤ θ.range := by
    rw [chartImpl, Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact ⟨IsLocalization.mk' (Localization.Away u)
      (⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : Algebra.adjoin R (Set.range y)) u₁, (hAdjoinRange_3 _ _ :)⟩
  let e := AlgEquiv.ofInjective θ hinj
  refine ⟨χ.comp (e.symm.toAlgHom.comp (Subalgebra.inclusion hle)).toRingHom, fun b => ?_⟩
  change χ ((e.symm.toAlgHom.comp (Subalgebra.inclusion hle)) (algebraMap R _ b)) = x b
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R (Algebra.adjoin R (Set.range y)) (Localization.Away u),
    IsLocalization.lift_eq]
  simp

theorem ringHomKer_13 [CharZero K] {B : Type} [CommRing B] [Algebra B K] [FaithfulSMul B K]
    [IsNoetherianRing B] [Fintype ι] [LinearOrder ι] [Finite ν] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (P : DerivDerivationVolumeMinorData B ν g y) (P' : DerivDerivationVolumeMinorData (subalgebraInProof_31 B K) ν g y)
    (hd : ∀ j f, P'.deriv j f = P.deriv j f) (hc : P'.carrierInProof_2 = P.carrierInProof_2) (hvImpl : P'.volume = P.volume) (c₀ : ι)
    (hf : P'.ChartDerivCondition c₀) (hsmImpl : SmoothChartCondition_2 (subalgebraInProof_31 B K) y) (hg : MvPolynomialAevalCondition_11 (subalgebraInProof_31 B K) y)
    (hsecImpl : ∀ 𝔪 : Ideal (subalgebraInProof_31 B K), 𝔪.IsMaximal →
      ∃ s : Algebra.adjoin (subalgebraInProof_31 B K) (Set.range y) →ₐ[subalgebraInProof_31 B K] subalgebraInProof_31 B K,
        s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    {n₀ n r : ℕ} (hn₀ : ∀ (B' : Type) [CommRing B'] [Algebra (subalgebraInProof_31 B K) B'] (q m : ℕ), n₀ ≤ m →
      UniformCechExactness.CardFilterCardCondition (UniformCechExactness.endMvPolynomial (RingHom.ker (aeval (R := subalgebraInProof_31 B K) y)) (Unit →₀ B'))
        (UniformCechExactness.submoduleMvPolynomial_3 (RingHom.ker (aeval (R := subalgebraInProof_31 B K) y)) (Unit →₀ B')) q m)
    (hn : n₀ ≤ n) (hp : Module.Projective B (iteratedPreimage B y n)) (hr : Module.finrank B (iteratedPreimage B y n) = r + 1)
    {L : Type} [Fintype L] (l : L → iteratedPreimage B y (n + 2) →ₗ[B] B)
    (hl : ∃ s : L → iteratedPreimage B y (n + 2), ∀ t, t = ∑ j, l j t • s j) :
    ∃ N : ℕ, 0 < N ∧ ∀ (A : Type) [Field A] (x : B →+* A), (N : A) ≠ 0 → ∃ β : Fin r → Fin n → ι,
      LinearIndependent A fun b (j : (Fin g → ν) × Fin g × L) => x (l j.2.2
        ⟨_, P.fieldMemIteratedPreimage hy j.1 j.2.1 c₀ (depMemIteratedPreimage _ y (β b))⟩) := by
  have : IsNoetherianRing (subalgebraInProof_31 B K) :=
    IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) _ inferInstance
  exact existsLinearIndependent hy P P' hd hc hvImpl c₀ hf hsmImpl
    (fun I => ringHomKer_12 hy hg I (hn₀ _ 1 n hn))
    (fun I => ringHomKer_16 hy hg I (hn₀ _ 0 n hn))
    (fun 𝔪 _ => hsecImpl 𝔪 inferInstance) hp hr l hl

theorem iteratedPreimageLtRingHom (hS : UniformCechExactness.IsNoetherianRingLinearOrderCondition) [IsNoetherianRing R] [CharZero K] [Fintype ι]
    [LinearOrder ι] [Finite ν] [Finite κ] [Finite θ] (hinj : Function.Injective (algebraMap R K)) (σ : K →+* K)
    (hR : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
      (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d)
    (y : ι → K) (hy : ∀ a, y a ≠ 0) (powersInProof : ∀ a, σ (y a) = y a) (c₀ : ι) (h : κ → R) (hh : ∀ i, h i ≠ 0) (t : θ → R)
    (ht : ∀ a, σ (algebraMap R K (t a)) = 2 * algebraMap R K (t a))
    (hspanImpl : ∀ i, Ideal.span (Set.range fun a => algebraMap R (localizationAwayMap K (h i)) (t a)) = ⊤)
    (P : ∀ i, DerivDerivationVolumeMinorData (localizationAwayMap K (h i)) ν g y) (P' : ∀ i, DerivDerivationVolumeMinorData (subalgebraInProof_31 (localizationAwayMap K (h i)) K) ν g y)
    (hd : ∀ i j f, (P' i).deriv j f = (P i).deriv j f) (hc : ∀ i, (P' i).carrierInProof_2 = (P i).carrierInProof_2)
    (hvImpl : ∀ i, (P' i).volume = (P i).volume) (hf : ∀ i, (P' i).ChartDerivCondition c₀)
    (hsmImpl : ∀ i, SmoothChartCondition_2 (localizationAwayMap K (h i)) y) (hsmImpl_2 : ∀ i, SmoothChartCondition_2 (subalgebraInProof_31 (localizationAwayMap K (h i)) K) y)
    (hg : ∀ i, MvPolynomialAevalCondition_11 (localizationAwayMap K (h i)) y) (hg' : ∀ i, MvPolynomialAevalCondition_11 (subalgebraInProof_31 (localizationAwayMap K (h i)) K) y)
    (hsecImpl : ∀ i (𝔪 : Ideal (subalgebraInProof_31 (localizationAwayMap K (h i)) K)), 𝔪.IsMaximal →
      ∃ s : Algebra.adjoin (subalgebraInProof_31 (localizationAwayMap K (h i)) K) (Set.range y) →ₐ[subalgebraInProof_31 (localizationAwayMap K (h i)) K]
        subalgebraInProof_31 (localizationAwayMap K (h i)) K, s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪) :
    ∃ (n r L d N : ℕ) (v : Fin L → (Fin (n + 2) → ι) → R)
      (l : ∀ i, Fin L → iteratedPreimage (localizationAwayMap K (h i)) y (n + 2) →ₗ[localizationAwayMap K (h i)] localizationAwayMap K (h i)), 0 < N ∧
      (∀ i (B' : Type) [CommRing B'] [Algebra (localizationAwayMap K (h i)) B'] (q m : ℕ), n ≤ m →
        UniformCechExactness.CardFilterCardCondition (UniformCechExactness.endMvPolynomial (RingHom.ker (aeval (R := localizationAwayMap K (h i)) y)) (Unit →₀ B'))
          (UniformCechExactness.submoduleMvPolynomial_3 (RingHom.ker (aeval (R := localizationAwayMap K (h i)) y)) (Unit →₀ B')) q m) ∧
      (∀ i, Module.Projective (localizationAwayMap K (h i)) (iteratedPreimage (localizationAwayMap K (h i)) y n)) ∧
      (∀ i, Module.finrank (localizationAwayMap K (h i)) (iteratedPreimage (localizationAwayMap K (h i)) y n) = r + 1) ∧
      (∀ j γ, σ (algebraMap R K (v j γ)) = 2 ^ d * algebraMap R K (v j γ)) ∧
      (∀ i j γ, l i j ⟨depInProof_12 y γ, depMemIteratedPreimage _ _ _⟩ = algebraMap R _ (v j γ)) ∧
      (∀ i, ∃ s : Fin L → iteratedPreimage (localizationAwayMap K (h i)) y (n + 2), ∀ u, u = ∑ j, l i j u • s j) ∧
      ∀ i (A : Type) [Field A] (x : localizationAwayMap K (h i) →+* A), (N : A) ≠ 0 → ∃ β : Fin r → Fin n → ι,
        LinearIndependent A fun b (j : (Fin g → ν) × Fin g × Fin L) => x (l i j.2.2
          ⟨_, (P i).fieldMemIteratedPreimage hy j.1 j.2.1 c₀ (depMemIteratedPreimage _ y (β b))⟩) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have hnoe : ∀ i, IsNoetherianRing (localizationAwayMap K (h i)) := fun i => by
    have := isLocalizationAway hinj (hh i)
    exact IsLocalization.isNoetherianRing (Submonoid.powers (h i)) _ inferInstance
  have hIsNoetherianRingIdentity : ∀ i, IsNoetherianRing (subalgebraInProof_31 (localizationAwayMap K (h i)) K) := fun i => by
    have := hnoe i
    exact IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid (localizationAwayMap K (h i)) (nonZeroDivisors ℤ)) _
      inferInstance
  choose n₁ hn₁ using fun i => by
    have := hnoe i
    exact ringHomBound_4 hS hy (hg i) (hsmImpl i)
  choose n₂ hn₂ using fun i => by
    have := hIsNoetherianRingIdentity i
    exact ringHomBound_4 hS hy (hg' i) (hsmImpl_2 i)
  set n := ∑ i, (n₁ i + n₂ i) with hn
  have hle : ∀ i, n₁ i + n₂ i ≤ n := fun i =>
    Finset.single_le_sum (f := fun i => n₁ i + n₂ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hvan : ∀ i (B' : Type) [CommRing B'] [Algebra (localizationAwayMap K (h i)) B'] (q m : ℕ), n ≤ m →
      UniformCechExactness.CardFilterCardCondition (UniformCechExactness.endMvPolynomial (RingHom.ker (aeval (R := localizationAwayMap K (h i)) y)) (Unit →₀ B'))
        (UniformCechExactness.submoduleMvPolynomial_3 (RingHom.ker (aeval (R := localizationAwayMap K (h i)) y)) (Unit →₀ B')) q m :=
    fun i B' _ _ q m hm => hn₁ i B' q m (by have := hle i; omega)
  have hproj : ∀ i m, n ≤ m → Module.Projective (localizationAwayMap K (h i)) (iteratedPreimage (localizationAwayMap K (h i)) y m) := fun i m hm => by
    have := hnoe i
    exact ringHomKer_4 hy (hg i) (hsmImpl i) fun B' _ _ => hvan i B' 0 m hm
  obtain ⟨L, d, v, l, hValuationPolynomial, hlv, hls⟩ :=
    iteratedPreimageEqSum_3 hinj σ hR y powersInProof h hh t ht hspanImpl (n + 2) fun i => hproj i _ (by omega)
  have hpos := finrankPos_7 hinj c₀ (hy c₀) n
  have hr : ∀ i, Module.finrank (localizationAwayMap K (h i)) (iteratedPreimage (localizationAwayMap K (h i)) y n) =
      Module.finrank R (iteratedPreimage R y n) - 1 + 1 := fun i => by
    rw [finrankIdentity_26 hinj (hh i)]
    omega
  choose N inlInr hN using fun i => by
    have := hnoe i
    exact ringHomKer_13 hy (P i) (P' i) (hd i) (hc i) (hvImpl i) c₀ (hf i) (hsmImpl_2 i) (hg' i)
      (hsecImpl i) (hn₂ i) (by have := hle i; omega) (hproj i n le_rfl) (hr i) (l i) (hls i)
  refine ⟨n, _, L, d, ∏ i, N i, v, l, Finset.prod_pos fun i _ => inlInr i, hvan, fun i => hproj i n le_rfl, hr, hValuationPolynomial,
    hlv, hls, fun i A _ x hx => hN i A x fun h0 => hx ?_⟩
  rw [Nat.cast_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) h0

end Arithmetic.AbelianHeights
