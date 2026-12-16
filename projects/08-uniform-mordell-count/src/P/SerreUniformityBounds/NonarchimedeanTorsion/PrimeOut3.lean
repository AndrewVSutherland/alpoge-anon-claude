module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve Matrix
open scoped MatrixGroups

private def corollariesInProof_327 {R : Type} [CommRing R] (x y : Fin 2 → R) : R := x 0 * y 1 - x 1 * y 0

private lemma mulEqDet_5 {R : Type} [CommRing R] (t : R) (G : Matrix (Fin 2) (Fin 2) R)
    (x y : Fin 2 → R) :
    corollariesInProof_327 (![x 0, t * x 1] ᵥ* G) (![y 0, t * y 1] ᵥ* G) = G.det * t * corollariesInProof_327 x y := by
  simp [corollariesInProof_327, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma corollariesIdentity_17 {R : Type} [CommRing R] (l s c : R) (u b : Fin 2 → R) :
    corollariesInProof_327 (l • u) (s • b + c • u) = l * s * corollariesInProof_327 u b := by
  simp [corollariesInProof_327]
  ring

private lemma existsEqOneOrSelfOfDvdDvdOfModEqZero (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, CorollariesCondition_3 p n s k := by
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h3Impl : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h8Impl : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  obtain ⟨s, k, hsk⟩ : ∃ s k : ℕ, p % 3 = 2 ∧ s = 1 ∧ k = 2 ∨ p % 3 = 1 ∧ s = 17 ∧ k = 10 := by
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
    · exact ⟨17, 10, Or.inr ⟨h, rfl, rfl⟩⟩
    · exact ⟨1, 2, Or.inl ⟨h, rfl, rfl⟩⟩
  unfold CorollariesCondition_3
  rcases h8Impl with h | h | h | h
  · exact ⟨7, s, k, by simp, by omega, hsk⟩
  · exact ⟨13, s, k, by simp, by omega, hsk⟩
  · exact ⟨19, s, k, by simp, by omega, hsk⟩
  · exact ⟨1, s, k, by simp, by omega, hsk⟩

private lemma isPrimitiveRoot_10 {F : Type} [Field F] (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (ζ : AlgebraicClosure F)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) : IsPrimitiveRoot ζ p := by
  refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
  rw [hζ]
  have hpowImpl : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p)) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [hpowImpl, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [hpowImpl, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma algebraicClosureInProof_11 (F : Type) [Field F] [NumberField F] :
    Nonempty (AlgebraicClosure F →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  exact ⟨(IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure F) (M := ℂ)).toRingHom⟩

private lemma mapNsmulNsmulEqMulEq {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M]
    (φ : (Fin 2 → ZMod p) →+ M) (r : ZMod p) (z : Fin 2 → ZMod p) :
    φ (r • z) = r.val • φ z := by
  rw [← map_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

private lemma valueEqZero_622 {p : ℕ} (z : Fin 2 → ZMod p) : p • z = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma vAddPos_2 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (x : F)
    (hx : x ≠ 0) (h : w.valuation F x < 1) : 0 < vAdd w x := by
  have h0 : w.valuation F x ≠ 0 := by simpa using hx
  have : WithZero.log (w.valuation F x) < WithZero.log (1 : WithZero (Multiplicative ℤ)) :=
    (WithZero.log_lt_log h0 one_ne_zero).2 h
  simp only [WithZero.log_one] at this
  unfold vAdd
  omega

theorem primeOut_11 : CorollariesCondition_464 := by
  classical
  intro hTypeInProof_16 hpreimageSub_5 hTS withTopInProof_5 coeApply F _ _ W p _ w e hΔ hPBound_4 hwp he valuationWithZero_4 S hS
  have hp : p.Prime := Fact.out
  obtain ⟨n, s₀, k, hType⟩ := existsEqOneOrSelfOfDvdDvdOfModEqZero p hp (by omega)
  obtain ⟨κ, hκ⟩ := hTS n hType.1
  obtain ⟨ρ, hρ⟩ := withTopInProof_5 p (by omega)
  obtain ⟨ι⟩ := algebraicClosureInProof_11 F
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hinj := (ι.comp (algebraMap F (AlgebraicClosure F))).injective
    have h1728 : (1728 : F) * W.Δ = 0 := by
      apply hinj
      simp only [RingHom.comp_apply, map_zero]
      rw [W.c_relation, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
    exact hΔ ((mul_eq_zero.1 h1728).resolve_left (by norm_num))
  obtain ⟨τ, μ, -, hmodImpl, -⟩ := coeApply _ _ hc
  obtain ⟨e', f, ζ, heImpl, -, hζ, hact⟩ := hpreimageSub_5 F W p n s₀ k κ ρ ι τ μ hΔ hPBound_4 hType hκ hρ hmodImpl
  have hprim : IsPrimitiveRoot ζ p := isPrimitiveRoot_10 p ι ζ hζ
  obtain ⟨v, D, u', hpreimageSub, hu', infinitePlaceInProof_41, hD, hColMembership⟩ := hTypeInProof_16 F W p w e' hΔ (by omega) hwp heImpl valuationWithZero_4
  obtain ⟨σ, hAlgEquivIdentity, t, g, htS, valuationCondition_93⟩ : ∃ σ ∈ D, ∃ (t : ZMod p) (g : SL(2, ZMod p)), t ∉ S ∧
      ∀ a, pointsAlgebraicClosure W σ (e' a) = e' (![a 0, t * a 1] ᵥ* g.1) := by
    by_contra hcon
    push Not at hcon
    have hsub : {y | ∃ σ ∈ D, σ ζ = y} ⊆
        ((S.image fun t : ZMod p => ζ ^ t.val : Finset (AlgebraicClosure F)) :
          Set (AlgebraicClosure F)) := by
      rintro y ⟨σ, hσ, rfl⟩
      obtain ⟨t, g, h1, h2, -⟩ := hact σ
      rw [Finset.coe_image]
      refine ⟨t, ?_, h1.symm⟩
      by_contra htS
      obtain ⟨a, ha⟩ := hcon σ hσ t g htS
      exact ha (h2 a)
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : (S.image fun t : ZMod p => ζ ^ t.val).card ≤ S.card := Finset.card_image_le
    have h3 := hColMembership ζ hprim
    have h4 : finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard ≤ finrank ℚ F * S.card :=
      Nat.mul_le_mul_left _ (h1.trans h2)
    omega
  obtain ⟨s, hs, hsa⟩ := hD σ hAlgEquivIdentity
  have periodPair : ∀ a, ∃ c : ZMod p, ![a 0, t * a 1] ᵥ* g.1 = s • a + c • u' := by
    intro a
    obtain ⟨c, hc⟩ := hsa a
    exact ⟨c, heImpl.1 ((valuationCondition_93 a).symm.trans hc)⟩
  obtain ⟨isUnitComap, hcu⟩ := periodPair u'
  have hlu : ![u' 0, t * u' 1] ᵥ* g.1 = (s + isUnitComap) • u' := by rw [hcu, add_smul]
  obtain ⟨b, hb⟩ : ∃ b : Fin 2 → ZMod p, corollariesInProof_327 u' b ≠ 0 := by
    by_cases h1 : u' 1 = 0
    · have h0 : u' 0 ≠ 0 := by
        intro h0
        apply hu'
        funext i
        fin_cases i <;> simp [h0, h1]
      exact ⟨![0, 1], by simpa [corollariesInProof_327] using h0⟩
    · exact ⟨![1, 0], by simpa [corollariesInProof_327] using h1⟩
  obtain ⟨cbImpl, hcb⟩ := periodPair b
  have hdetImpl := mulEqDet_5 t g.1 u' b
  rw [hlu, hcb, corollariesIdentity_17, Matrix.SpecialLinearGroup.det_coe, one_mul] at hdetImpl
  have hls : (s + isUnitComap) * s = t := mul_right_cancel₀ hb hdetImpl
  have hs2Impl : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  have hlt : s + isUnitComap = t * s := by rw [← hls, mul_assoc, hs2Impl, mul_one]
  have isOfFinAddOrderInProof_6 : ∀ x, p • e' x = 0 := fun x => by rw [← map_nsmul, valueEqZero_622, map_zero]
  obtain ⟨u, hu⟩ := he.2 _ (isOfFinAddOrderInProof_6 u')
  refine ⟨σ, u, t, s, ?_, htS, hs, ?_, ?_, ?_⟩
  · rintro rfl
    apply hu'
    apply heImpl.1
    rw [← hu, map_zero, map_zero]
  · rw [hu, valuationCondition_93, hlu, hlt, mapNsmulNsmulEqMulEq, mapNsmulNsmulEqMulEq e, hu]
  · intro a
    have addBoundCls : p • e a = 0 := by rw [← map_nsmul, valueEqZero_622, map_zero]
    obtain ⟨x, hx⟩ := heImpl.2 _ addBoundCls
    obtain ⟨c, hc⟩ := hsa x
    refine ⟨c, ?_⟩
    rw [← hx, hc]
    simp only [map_add, mapNsmulNsmulEqMulEq, hx, hu]
  · intro x y hx hy
    rw [hu]
    set r := icoTwoCubic (W.baseChange (AlgebraicClosure F)) p (e' u')
    obtain ⟨hna, -, hvalImpl, -, -⟩ := hpreimageSub
    have hN : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
      have h0 : Ideal.absNorm w.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot
      have h1 : Ideal.absNorm w.asIdeal ≠ 1 :=
        Ideal.absNorm_eq_one_iff.not.mpr w.isPrime.ne_top
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.asIdeal)
    have hAlgebraMapEqBy_47 : ∀ z : F, w.valuation F z < 1 → v (algebraMap F _ z) < 1 := by
      intro z hz
      by_cases hz0Impl : z = 0
      · simp [hz0Impl]
      rw [hvalImpl z hz0Impl]
      exact zpow_lt_one_of_neg₀ hN (by linarith [vAddPos_2 w z hz0Impl hz])
    have hpos : 0 < vAdd w (p : F) :=
      vAddPos_2 w _ (Nat.cast_ne_zero.mpr hp.ne_zero) hwp
    have hVAddEqBy_5 : vAdd w (jInv W) < 0 := by
      by_contra hj
      push Not at hj
      have : (0 : ℤ) < (p : ℤ) ^ 2 - 1 := by
        have : (20 : ℤ) ≤ p := by exact_mod_cast hPBound_4
        nlinarith
      nlinarith
    have hj0 : jInv W ≠ 0 := by
      intro h
      rw [h] at hVAddEqBy_5
      simp [vAdd] at hVAddEqBy_5
    have hvj : 1 < v (algebraMap F _ (jInv W)) := by
      rw [hvalImpl _ hj0]
      exact one_lt_zpow₀ hN (by linarith)
    have hVrEqExp : 1 < v r := by
      have : v (algebraMap F _ (jInv W)) ≤ v (algebraMap F _ (jInv W)) ^ (p - 1) :=
        le_self_pow₀ hvj.le (by omega)
      linarith
    intro heq
    have hr2Impl : r ^ 2 = algebraMap F _ x * r + -algebraMap F _ y := by linear_combination heq
    have hle := hna (algebraMap F _ x * r) (-algebraMap F _ y)
    rw [← hr2Impl, map_pow, map_mul, v.map_neg] at hle
    have hx' := hAlgebraMapEqBy_47 x hx
    have hy' := hAlgebraMapEqBy_47 y hy
    have h0 : 0 ≤ v (algebraMap F _ x) := v.nonneg _
    rcases le_max_iff.1 hle with h | h
    · nlinarith
    · nlinarith

end Corollaries
