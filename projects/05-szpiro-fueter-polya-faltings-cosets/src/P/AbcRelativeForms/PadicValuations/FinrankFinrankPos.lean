module
public import P.AbcRelativeForms.PadicValuations.ArithmeticSubmoduleMatrixCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open NumberField IsDedekindDomain Arithmetic.WittVectorMethod.Core

section FiniteDimensionalSubalgebraCondition
variable {K : Type} [Field K] [NumberField K]

theorem valuationIdentityIdentity_58 (v : PrImpl K) {y z : K} (hy : y ≠ 0) (hz : z ≠ 0) :
    valuationIdentity v (y * z) = valuationIdentity v y + valuationIdentity v z := by
  unfold valuationIdentity
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

theorem valuationIdentityIdentity_46 (v : PrImpl K) (y : K) (m : ℤ) : valuationIdentity v (y ^ m) = m * valuationIdentity v y := by
  unfold valuationIdentity
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

theorem valuationIdentityIdentity_45 (v : PrImpl K) (y : K) : valuationIdentity v y⁻¹ = -valuationIdentity v y := by
  have h := valuationIdentityIdentity_46 v y (-1)
  rw [zpow_neg_one] at h
  rw [h]
  ring

theorem valuationIffValuationIdentity_3 (v : PrImpl K) {y : K} (hy : y ≠ 0) :
    v.valuation K y < 1 ↔ 0 < valuationIdentity v y := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (v.valuation K)).2 hy)
  unfold valuationIdentity
  conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  constructor <;> intro h <;> omega

theorem finitePlaceEqIdeal_4 (P : PrImpl K) {y : K} (hy : y ≠ 0) :
    FinitePlace.mk P y = (Ideal.absNorm P.asIdeal : ℝ) ^ (-valuationIdentity P y) := by
  have h0 := (Valuation.ne_zero_iff (P.valuation K)).2 hy
  have hu : WithZero.unzero h0 = Multiplicative.ofAdd (WithZero.log (P.valuation K y)) :=
    WithZero.coe_inj.1 (by rw [WithZero.coe_unzero]; exact (WithZero.exp_log h0).symm)
  have hl : WithZero.log (P.valuation K y) = -valuationIdentity P y := by
    unfold valuationIdentity
    ring
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ h0, hu,
    toAdd_ofAdd, hl]
  push_cast
  rfl

theorem posLogEqMax (P : PrImpl K) {x : K} (hx : x ≠ 0) :
    Real.posLog (FinitePlace.mk P x⁻¹) = max (valuationIdentity P x : ℝ) 0 * Real.log (Ideal.absNorm P.asIdeal) := by
  have hN : (1 : ℝ) < Ideal.absNorm P.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm P
  rw [finitePlaceEqIdeal_4 P (inv_ne_zero hx), valuationIdentityIdentity_45, neg_neg, Real.posLog_apply,
    Real.log_zpow, max_mul_of_nonneg _ _ (Real.log_nonneg hN.le), zero_mul, max_comm]

end FiniteDimensionalSubalgebraCondition

theorem valuationIdentityIdentity_65 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (P : PrImpl F) (w : PrImpl L) (ι : F →+* L)
    (hS : ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (ι y) < 1) :
    ∃ e : ℤ, 0 < e ∧ ∀ y : F, y ≠ 0 → valuationIdentity w (ι y) = e * valuationIdentity P y := by
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F P
  have hValueNeZero : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hValuationIdentityIdentity_22 : valuationIdentity P π = 1 := by
    unfold valuationIdentity
    rw [hπ, WithZero.log_exp]
    norm_num
  have hunit : ∀ u : F, u ≠ 0 → valuationIdentity P u = 0 → valuationIdentity w (ι u) = 0 := by
    intro u hu h0
    have h1 : ¬ 0 < valuationIdentity w (ι u) := by
      rw [← valuationIffValuationIdentity_3 w ((map_ne_zero ι).2 hu), ← hS, valuationIffValuationIdentity_3 P hu]
      omega
    have h2 : ¬ 0 < valuationIdentity w (ι u⁻¹) := by
      rw [← valuationIffValuationIdentity_3 w ((map_ne_zero ι).2 (inv_ne_zero hu)), ← hS,
        valuationIffValuationIdentity_3 P (inv_ne_zero hu), valuationIdentityIdentity_45]
      omega
    rw [map_inv₀, valuationIdentityIdentity_45] at h2
    omega
  refine ⟨valuationIdentity w (ι π), ?_, fun y hy => ?_⟩
  · rw [← valuationIffValuationIdentity_3 w ((map_ne_zero ι).2 hValueNeZero), ← hS, valuationIffValuationIdentity_3 P hValueNeZero,
      hValuationIdentityIdentity_22]
    exact one_pos
  · obtain ⟨k, hk⟩ : ∃ k, k = valuationIdentity P y := ⟨_, rfl⟩
    have hValuationLtOne_4 : π ^ (-k) ≠ 0 := zpow_ne_zero _ hValueNeZero
    have hz0Impl : y * π ^ (-k) ≠ 0 := mul_ne_zero hy hValuationLtOne_4
    have hzPImpl : valuationIdentity P (y * π ^ (-k)) = 0 := by
      rw [valuationIdentityIdentity_58 P hy hValuationLtOne_4, valuationIdentityIdentity_46, hValuationIdentityIdentity_22, mul_one]
      omega
    have hzw := hunit _ hz0Impl hzPImpl
    have hy' : y * π ^ (-k) * π ^ k = y := by
      rw [mul_assoc, ← zpow_add₀ hValueNeZero, neg_add_cancel, zpow_zero, mul_one]
    rw [← hk]
    conv_lhs => rw [← hy']
    rw [map_mul, valuationIdentityIdentity_58 w ((map_ne_zero ι).2 hz0Impl) ((map_ne_zero ι).2 (zpow_ne_zero _ hValueNeZero)), hzw,
      map_zpow₀, valuationIdentityIdentity_46]
    ring

theorem primeMemI {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime] :
    ∀ m : ℕ, 0 < m → (m : R) ∈ I → ∃ q : ℕ, q.Prime ∧ (q : R) ∈ I := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hmem
    have hm1 : m ≠ 1 := by
      rintro rfl
      exact hI.ne_top ((Ideal.eq_top_iff_one I).2 (by simpa using hmem))
    have hq := Nat.minFac_prime hm1
    obtain ⟨r, hr⟩ := Nat.minFac_dvd m
    have hr0 : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hr; omega)
    rw [hr, Nat.cast_mul] at hmem
    rcases hI.mem_or_mem hmem with h | h
    · exact ⟨_, hq, h⟩
    · have hrm : r < m := by
        have h2 := hq.two_le
        have h3 : r < m.minFac * r := by nlinarith
        omega
      exact ih r hrm hr0 h

theorem qIdentity_23 {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime] {q q' : ℕ}
    (hq : q.Prime) (hq' : q'.Prime) (h : (q : R) ∈ I) (h' : (q' : R) ∈ I) : q = q' := by
  by_contra hNeInProof
  obtain ⟨u, v, huv⟩ : IsCoprime (q : ℤ) (q' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hq').2 hNeInProof)
  apply hI.ne_top
  rw [Ideal.eq_top_iff_one]
  have h1 : ((u * q + v * q' : ℤ) : R) = 1 := by rw [huv]; simp
  rw [← h1]
  push_cast
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')


section primeAlgebraicNumbers
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]

theorem infinitePlaceIdentity_2 (f : InfinitePlace F → ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * f v = ∑ φ : F →+* ℂ, f (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun φ => f (InfinitePlace.mk φ))]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : ∀ φ ∈ Finset.univ.filter (fun φ : F →+* ℂ => InfinitePlace.mk φ = v),
      f (InfinitePlace.mk φ) = f v := fun φ hφ => by rw [(Finset.mem_filter.1 hφ).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

theorem finrankBound_83 [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ)
    (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card ≤ Module.finrank ℚ L := by
  letI : Algebra F L := (σ : F →+* L).toAlgebra
  haveI : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun r => (σ.commutes r).symm
  letI : Algebra F ℂ := φ.toAlgebra
  haveI : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  have hcard := AlgHom.card F L ℂ
  have htower := Module.finrank_mul_finrank ℚ F L
  let E := Finset.univ.filter fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ
  let ι : E → (L →ₐ[F] ℂ) := fun g =>
    { toRingHom := τ.comp (g.1 : L →+* L)
      commutes' := fun r => RingHom.congr_fun (Finset.mem_filter.1 g.2).2 r }
  have hinj : Function.Injective ι := by
    intro g g' h
    apply Subtype.ext
    apply AlgEquiv.ext
    intro y
    apply τ.injective
    exact DFunLike.congr_fun h y
  have hle := Fintype.card_le_of_injective ι hinj
  rw [Fintype.card_coe, hcard] at hle
  rw [← htower]
  exact Nat.mul_le_mul_left _ hle

theorem finrankIdentity_52 [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ)
    (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card = Module.finrank ℚ L := by
  refine le_antisymm (finrankBound_83 σ τ φ) (not_lt.1 fun hlt => ?_)
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    (t := (Finset.univ : Finset (F →+* ℂ)))
    (f := fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L)) (fun _ _ => Finset.mem_univ _)
  have hG : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have hE : Fintype.card (F →+* ℂ) = Module.finrank ℚ F := Embeddings.card F ℂ
  have h2 : ∑ ψ : F →+* ℂ, Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = ψ).card < ∑ finiteIndexInProof_42 : F →+* ℂ, Module.finrank ℚ L :=
    Finset.sum_lt_sum (fun ψ _ => finrankBound_83 σ τ ψ) ⟨φ, Finset.mem_univ _, hlt⟩
  rw [← Finset.mul_sum, ← hsum, Finset.card_univ, hG, Finset.sum_const, Finset.card_univ, hE,
    smul_eq_mul] at h2
  exact lt_irrefl _ h2

theorem finrankIdentity_34 (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (f : (F →+* ℂ) → ℝ) :
    (Module.finrank ℚ F : ℝ) * ∑ g : L ≃ₐ[ℚ] L, f ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) =
      Module.finrank ℚ L * ∑ φ : F →+* ℂ, f φ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L)),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have h1 : ∀ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ),
      f ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) = f φ := fun g hg => by rw [(Finset.mem_filter.1 hg).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  exact_mod_cast finrankIdentity_52 σ τ φ

theorem finrankEqCard_6 (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (x : F) :
    (Module.finrank ℚ F : ℝ) * ∑ᶠ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Nat.card (L ≃ₐ[ℚ] L) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x⁻¹) := by
  have htermImpl : ∀ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Real.posLog ‖((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹‖ := by
    intro g
    have h : ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹ = (τ (g (σ x)))⁻¹ := by
      show τ (g (σ x⁻¹)) = _
      rw [map_inv₀, map_inv₀, map_inv₀]
    rw [h, norm_inv, Real.posLog_apply, Real.log_inv, max_comm]
  have h := finrankIdentity_34 σ τ (fun φ => Real.posLog ‖φ x⁻¹‖)
  rw [finsum_eq_sum_of_fintype]
  simp only [htermImpl]
  rw [h, infinitePlaceIdentity_2 (fun v => Real.posLog (v x⁻¹)), IsGalois.card_aut_eq_finrank]
  simp only [InfinitePlace.apply]

end primeAlgebraicNumbers


section Finite
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]

theorem valuationIdentityPos_5 {K : Type} [Field K] [NumberField K] (v : PrImpl K) {q : ℕ} (hq : q ≠ 0)
    (h : (q : 𝓞 K) ∈ v.asIdeal) : 0 < valuationIdentity v (q : K) := by
  have h1 : v.valuation K (algebraMap (𝓞 K) K (q : 𝓞 K)) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) v _).2 h
  rw [map_natCast] at h1
  exact (valuationIffValuationIdentity_3 v (Nat.cast_ne_zero.2 hq)).1 h1

private theorem pIdentity_16 {P P' : PrImpl F}
    (h : ∀ y : F, P.valuation F y < 1 ↔ P'.valuation F y < 1) : P = P' := by
  apply HeightOneSpectrum.ext
  ext a
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P a,
    ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P' a]
  exact h _

theorem primeMemAsIdeal_2 (P : PrImpl F) : ∃ q : ℕ, q.Prime ∧ (q : 𝓞 F) ∈ P.asIdeal := by
  haveI := P.isPrime
  exact primeMemI P.asIdeal (Ideal.absNorm P.asIdeal)
    (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm P)) (Ideal.absNorm_mem P.asIdeal)

open scoped Classical in
theorem cardEqFinrank_11 (hPCImpl : NumberFieldIsGaloisCondition_8) (σ : F →ₐ[ℚ] L) (w : PrImpl L) (q : ℕ) (hw : Over w q)
    (P : PrImpl F) (hq : (q : 𝓞 F) ∈ P.asIdeal) {x : F} (hx : x ≠ 0) :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (FinitePlace.mk P x⁻¹) =
      Module.finrank ℚ F * ∑ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
        ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
        max (pMemIdeal w q (g (σ x))) 0 * Real.log q := by
  have hq0Impl : (q : F) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have ho := valuationIdentityPos_5 P hw.1.ne_zero hq
  have hValuationIdentityIdentity_18 : (0 : ℝ) < valuationIdentity P (q : F) := by exact_mod_cast ho
  have hov : ∀ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
      ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
      pMemIdeal w q (g (σ x)) = (valuationIdentity P x : ℝ) / valuationIdentity P (q : F) := by
    intro g hg
    obtain ⟨e, he, hordImpl⟩ :=
      valuationIdentityIdentity_65 P w ((g : L →+* L).comp (σ : F →+* L)) (Finset.mem_filter.1 hg).2
    have h1 := hordImpl x hx
    have h2 := hordImpl (q : F) hq0Impl
    have hx' : ((g : L →+* L).comp (σ : F →+* L)) x = g (σ x) := rfl
    have hq' : ((g : L →+* L).comp (σ : F →+* L)) (q : F) = (q : L) := map_natCast _ q
    rw [hx'] at h1
    rw [hq'] at h2
    have heImpl : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    unfold pMemIdeal
    rw [h1, h2]
    push_cast
    rw [mul_div_mul_left _ _ heImpl]
  have hPosLog_4 := hPCImpl L F σ w q P hw hq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hPosLog_4
  have hm : max ((valuationIdentity P x : ℝ) / valuationIdentity P (q : F)) 0 * valuationIdentity P (q : F) = max (valuationIdentity P x : ℝ) 0 := by
    rw [max_mul_of_nonneg _ _ hValuationIdentityIdentity_18.le, div_mul_cancel₀ _ hValuationIdentityIdentity_18.ne', zero_mul]
  rw [posLogEqMax P hx, Finset.sum_congr rfl fun g hg => by rw [hov g hg], Finset.sum_const,
    nsmul_eq_mul]
  linear_combination (-(max ((valuationIdentity P x : ℝ) / valuationIdentity P (q : F)) 0)) * hPosLog_4 -
    ((Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)) * hm

theorem sumBound_118 {α β γ : Type} [DecidableEq γ] [Fintype β] [DecidableEq β] (T : Finset α)
    (S : α → Finset β) (submoduleMatrixProjectiveVarieties : α → γ) (H : γ → β → ℝ) (Q : Finset γ) (hH : ∀ q g, 0 ≤ H q g)
    (hQ : ∀ v ∈ T, submoduleMatrixProjectiveVarieties v ∈ Q)
    (hinj : ∀ v₁ ∈ T, ∀ v₂ ∈ T, ∀ g, g ∈ S v₁ → g ∈ S v₂ → submoduleMatrixProjectiveVarieties v₁ = submoduleMatrixProjectiveVarieties v₂ → v₁ = v₂) :
    ∑ v ∈ T, ∑ g ∈ S v, H (submoduleMatrixProjectiveVarieties v) g ≤ ∑ q ∈ Q, ∑ g : β, H q g := by
  have hInjOnEqBy_5 : Set.InjOn (fun p : (Σ _ : α, β) => (submoduleMatrixProjectiveVarieties p.1, p.2)) ↑(T.sigma S) := by
    rintro ⟨v₁, g₁⟩ h₁ ⟨v₂, g₂⟩ h₂ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hq, hg⟩ := h
    subst hg
    have m₁ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₁)
    have m₂ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₂)
    have := hinj v₁ m₁.1 v₂ m₂.1 g₁ m₁.2 m₂.2 hq
    subst this
    rfl
  have hsub : (T.sigma S).image (fun p => (submoduleMatrixProjectiveVarieties p.1, p.2)) ⊆ Q ×ˢ (Finset.univ : Finset β) := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    exact Finset.mem_product.2 ⟨hQ _ (Finset.mem_sigma.1 hp).1, Finset.mem_univ _⟩
  calc ∑ v ∈ T, ∑ g ∈ S v, H (submoduleMatrixProjectiveVarieties v) g = ∑ p ∈ T.sigma S, H (submoduleMatrixProjectiveVarieties p.1) p.2 :=
        (Finset.sum_sigma T S (fun p => H (submoduleMatrixProjectiveVarieties p.1) p.2)).symm
    _ = ∑ r ∈ (T.sigma S).image (fun p => (submoduleMatrixProjectiveVarieties p.1, p.2)), H r.1 r.2 :=
        (Finset.sum_image (f := fun r => H r.1 r.2) hInjOnEqBy_5).symm
    _ ≤ ∑ r ∈ Q ×ˢ (Finset.univ : Finset β), H r.1 r.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hH r.1 r.2
    _ = ∑ q ∈ Q, ∑ g : β, H q g := Finset.sum_product _ _ _

theorem supportGtMax (σ : F →ₐ[ℚ] L) (w : Nat.Primes → PrImpl L)
    (hw : ∀ q : Nat.Primes, Over (w q) q) {x : F} (hx : x ≠ 0) :
    (Function.support fun q : Nat.Primes => ∑ᶠ g : L ≃ₐ[ℚ] L,
      max (pMemIdeal (w q) q (g (σ x))) 0 * Real.log q).Finite := by
  have hInjectiveEqBy_7 : Function.Injective fun q : Nat.Primes => FinitePlace.mk (w q) := by
    intro q₁ q₂ h
    have h' : w q₁ = w q₂ := by
      have := congrArg FinitePlace.maximalIdeal h
      simpa only [FinitePlace.maximalIdeal_mk] using this
    haveI : (w q₁).asIdeal.IsPrime := (w q₁).isPrime
    have h2 : ((q₂ : ℕ) : 𝓞 L) ∈ (w q₁).asIdeal := by rw [h']; exact (hw q₂).2
    exact Subtype.ext (qIdentity_23 (w q₁).asIdeal q₁.prop q₂.prop (hw q₁).2 h2)
  have hgx : ∀ g : L ≃ₐ[ℚ] L, g (σ x) ≠ 0 := fun g => by simpa using hx
  have hMulSupportIdentity : ∀ g : L ≃ₐ[ℚ] L, (Function.mulSupport fun v : FinitePlace L => v (g (σ x))).Finite :=
    fun g => FinitePlace.hasFiniteMulSupport (hgx g)
  refine (Set.finite_iUnion fun g => Set.Finite.preimage hInjectiveEqBy_7.injOn (hMulSupportIdentity g)).subset ?_
  intro q hq
  rw [Function.mem_support, finsum_eq_sum_of_fintype] at hq
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  refine Set.mem_iUnion.2 ⟨g, ?_⟩
  show FinitePlace.mk (w q) (g (σ x)) ≠ 1
  have hov : 0 < pMemIdeal (w q) q (g (σ x)) := by
    by_contra hle
    push_neg at hle
    apply hg
    rw [max_eq_right hle, zero_mul]
  have hLogEqMulNonneg_5 : (0 : ℝ) < valuationIdentity (w q) ((q : ℕ) : L) := by
    exact_mod_cast valuationIdentityPos_5 (w q) q.prop.ne_zero (hw q).2
  have hk : (0 : ℝ) < valuationIdentity (w q) (g (σ x)) := by
    unfold pMemIdeal at hov
    exact (div_pos_iff_of_pos_right hLogEqMulNonneg_5).1 hov
  have hN : (1 : ℝ) < Ideal.absNorm (w q).asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm (w q)
  rw [finitePlaceEqIdeal_4 _ (hgx g)]
  intro h1
  have h2 := congrArg Real.log h1
  rw [Real.log_zpow, Real.log_one] at h2
  push_cast at h2
  nlinarith [Real.log_pos hN]

theorem cardLeFinrank_10 (hPCImpl : NumberFieldIsGaloisCondition_8) (σ : F →ₐ[ℚ] L) (w : Nat.Primes → PrImpl L)
    (hw : ∀ q : Nat.Primes, Over (w q) q) {x : F} (hx : x ≠ 0) :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) ≤
      Module.finrank ℚ F * ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L,
        max (pMemIdeal (w q) q (g (σ x))) 0 * Real.log q := by
  classical
  have hTfin : (Function.mulSupport fun v : FinitePlace F => v x⁻¹).Finite :=
    FinitePlace.hasFiniteMulSupport (inv_ne_zero hx)
  have hFinitePlaceEqHTfin : ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) = ∑ v ∈ hTfin.toFinset, Real.posLog (v x⁻¹) := by
    apply finsum_eq_sum_of_support_subset
    intro v hvImpl
    rw [Set.Finite.coe_toFinset]
    intro h1
    apply hvImpl
    show Real.posLog (v x⁻¹) = 0
    rw [show v x⁻¹ = 1 from h1, Real.posLog_one]
  generalize hTfin.toFinset = T at hFinitePlaceEqHTfin
  have hex : ∀ v : FinitePlace F, ∃ q : Nat.Primes, ((q : ℕ) : 𝓞 F) ∈ (FinitePlace.maximalIdeal v).asIdeal :=
    fun v => (primeMemAsIdeal_2 _).elim fun q h => ⟨⟨q, h.1⟩, h.2⟩
  choose quantitativeInProof_4 hqm using hex
  obtain ⟨c, hc⟩ : ∃ c : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ, ∀ q g, max (pMemIdeal (w q) q (g (σ x))) 0 * Real.log q = c q g :=
    ⟨_, fun _ _ => rfl⟩
  have c0 : ∀ q g, 0 ≤ c q g := fun q g => hc q g ▸ mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg _)
  have hA : ∀ v : FinitePlace F, ∃ A : Finset (L ≃ₐ[ℚ] L), (∀ g ∈ A, ∀ y : F,
      (FinitePlace.maximalIdeal v).valuation F y < 1 ↔ (w (quantitativeInProof_4 v)).valuation L (g (σ y)) < 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (v x⁻¹) = Module.finrank ℚ F * ∑ g ∈ A, c (quantitativeInProof_4 v) g := fun v => by
    have h := cardEqFinrank_11 hPCImpl σ (w (quantitativeInProof_4 v)) (quantitativeInProof_4 v) (hw (quantitativeInProof_4 v)) (FinitePlace.maximalIdeal v) (hqm v) hx
    rw [FinitePlace.mk_maximalIdeal] at h
    simp only [hc] at h
    exact ⟨_, fun g hg => (Finset.mem_filter.1 hg).2, h⟩
  choose A hA₁ hA₂ using hA
  have hAevalEqBy_4 := supportGtMax σ w hw hx
  simp only [hc] at hAevalEqBy_4 ⊢
  rw [hFinitePlaceEqHTfin, Finset.mul_sum, Finset.sum_congr rfl fun v _ => hA₂ v, ← Finset.mul_sum,
    finsum_eq_sum_of_support_subset _ (s := hAevalEqBy_4.toFinset ∪ T.image quantitativeInProof_4)
      fun q hq => Finset.mem_coe.2 (Finset.mem_union_left _ (hAevalEqBy_4.mem_toFinset.2 hq))]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun q _ => finsum_eq_sum_of_fintype (c q)]
  refine sumBound_118 T A quantitativeInProof_4 c _ c0 (fun v hvImpl => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvImpl)) ?_
  intro v₁ _ v₂ _ g hg₁ hg₂ hq
  have h2 := hA₁ v₂ g hg₂
  rw [← hq] at h2
  have hP : FinitePlace.maximalIdeal v₁ = FinitePlace.maximalIdeal v₂ :=
    pIdentity_16 fun y => (hA₁ v₁ g hg₁ y).trans (h2 y).symm
  rw [← FinitePlace.mk_maximalIdeal v₁, hP, FinitePlace.mk_maximalIdeal]

end Finite

theorem finrankFinrankPos_19 : NumberFieldIsGaloisCondition_16 := by
  intro hPCImpl L F _ _ _ _ _ σ w τ x hw hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have hfin := cardLeFinrank_10 hPCImpl σ w hw hx
  have hinf := finrankEqCard_6 σ τ x
  unfold AbcStatement.ht primesLog_2
  beta_reduce
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq, div_le_div_iff₀ hd hn]
  nlinarith [hfin, hinf]

end Arithmetic.WittVectorMethod.NumberFieldSide
