import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.NormEqOne
import P.ClassFieldTheory.ArtinReciprocity.IsArithFrobAtRestrictNormal
import P.ClassFieldTheory.ArtinReciprocity.IsArithFrobAtValuationBound
import P.ClassFieldTheory.ArtinReciprocity.InertiaIffRamificationIdx

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem powEqValuationBound_2 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) (hp0 : p ≠ ⊥) (n : ℕ) :
    uniqueFactorizationMonoidInProof_2 K L ψ (p ^ n) = (ψ (valuationBound_3 K L p) : ℂ) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, topEqOne]
  | succ n ih =>
    have hpn : p ^ n ≠ ⊥ := pow_ne_zero n hp0
    rw [pow_succ, mulIdentity_87 ψ hpn hp0, ih, valuationBoundIdentity_6 ψ hp hp0, pow_succ]

private theorem idealEqUnder {K E : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] (P : Ideal (𝓞 E)) [P.IsMaximal] :
    Ideal.relNorm (𝓞 K) P = (P.under (𝓞 K)) ^ P.inertiaDeg (𝓞 K) := by
  have : PerfectField (FractionRing (𝓞 K)) := inferInstance
  exact Ideal.relNorm_eq_pow_of_isMaximal P (P.under (𝓞 K))

private theorem idealEqRestrictScalars_2 {K E L L' : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] [IsGalois E L']
    (hab : ∀ a b : Gal(L'/K), a * b = b * a) (ψ : Gal(L/K) →* ℂˣ) {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : ζ ^ Q = 1) (P : Ideal (𝓞 E)) (hSubringGtMvPolynomial : P.IsMaximal) (hPQ : ((Q : ℕ) : 𝓞 E) ∉ P)
    (isDedekindDomainHeightOneSpectrum_8 : ¬ IdealIsMaximalCondition K L' (P.under (𝓞 K))) :
    ∃ g : Gal(L'/E), uniqueFactorizationMonoidInProof_2 K L ψ (Ideal.relNorm (𝓞 K) P) =
      ψ ((g.restrictScalars K).restrictNormal L) ∧ g • ζ = ζ ^ Ideal.absNorm P := by
  set p := P.under (𝓞 K) with hSpanIdentity
  have hpmImpl : p.IsMaximal := Ideal.IsMaximal.under (𝓞 K) P
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hpmImpl (RingOfIntegers.not_isField K)
  obtain ⟨P', hMonicIdentity, hIdealExistsMaximalIdealLiesOverOf_3⟩ : ∃ P' : Ideal (𝓞 L'), P'.IsMaximal ∧ P'.LiesOver P :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral P
  have hUnderEqIdeal_3 : P'.under (𝓞 E) = P := (Ideal.LiesOver.over (P := P') (p := P)).symm
  have hUnderEqIdeal : P'.under (𝓞 K) = p := by rw [hSpanIdentity, ← hUnderEqIdeal_3, Ideal.under_under]
  have hInertiaEqBot_2 : P'.inertia Gal(L'/K) = ⊥ := inertiaEqBot isDedekindDomainHeightOneSpectrum_8 P' hUnderEqIdeal
  have hPowIdentity_324 : ¬ IdealIsMaximalCondition E L' P := by
    rintro ⟨LatticeSubmoduleCondition, hIdealExistsMaximalIdealLiesOverOf_2, hHf, hAevalGtElim⟩
    apply hAevalGtElim
    have := hIdealExistsMaximalIdealLiesOverOf_2
    have hK : LatticeSubmoduleCondition.inertia Gal(L'/K) = ⊥ :=
      inertiaEqBot isDedekindDomainHeightOneSpectrum_8 LatticeSubmoduleCondition (by rw [hSpanIdentity, ← hHf, Ideal.under_under])
    rw [eq_bot_iff]
    intro σ hσ
    have h1 : σ.restrictScalars K ∈ LatticeSubmoduleCondition.inertia Gal(L'/K) := by
      rw [Ideal.mem_inertia] at hσ ⊢
      exact hσ
    rw [hK, Subgroup.mem_bot] at h1
    rw [Subgroup.mem_bot]
    exact AlgEquiv.restrictScalars_injective K (h1.trans rfl)
  have hMulIdentity_201 : ∀ a b : Gal(L'/E), a * b = b * a := fun a b =>
    AlgEquiv.restrictScalars_injective K (hab (a.restrictScalars K) (b.restrictScalars K))
  set g := valuationBound_3 E L' P with hgdef
  have hg : IsArithFrobAt (𝓞 E) g P' := isArithFrobAtValuationBound hMulIdentity_201 hSubringGtMvPolynomial hPowIdentity_324 P' hUnderEqIdeal_3
  set F := valuationBound_3 K L' p with hArgIdentity
  have hF : IsArithFrobAt (𝓞 K) F P' := isArithFrobAtValuationBound hab hpmImpl isDedekindDomainHeightOneSpectrum_8 P' hUnderEqIdeal
  have constantHImpl : g.restrictScalars K = F ^ P.inertiaDeg (𝓞 K) := by
    have h := restrictScalarsMemInertia (K := K) P' g hg F hF
    rw [hInertiaEqBot_2, Subgroup.mem_bot, hUnderEqIdeal_3, mul_inv_eq_one] at h
    exact h
  set P'' := P'.under (𝓞 L) with pUnder
  have hPEqIdeal : P''.under (𝓞 K) = p := by rw [Ideal.under_under, hUnderEqIdeal]
  have hSubmoduleLeM : IsArithFrobAt (𝓞 K) (F.restrictNormal L) P'' :=
    isArithFrobAtRestrictNormal P' F hF
  have hPowEqCast : ∀ a b : Gal(L/K), a * b = b * a := by
    intro a b
    obtain ⟨a', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) L' a
    obtain ⟨b', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) L' b
    rw [← map_mul, ← map_mul, hab]
  have hAlgebraMapIdentity_121 : P''.inertia Gal(L/K) = ⊥ := by
    rw [IicPrimeCardCondition.inertiaIffRamificationIdx]
    have h1 : P'.ramificationIdx (𝓞 K) = 1 := IicPrimeCardCondition.inertiaIffRamificationIdx.mp hInertiaEqBot_2
    have h2 := Ideal.ramificationIdx_tower (R := 𝓞 K) (q := P'') (r := P')
    rw [h1] at h2
    exact Nat.eq_one_of_mul_eq_one_right h2.symm
  have hValuationBoundEqRestrictNormal : valuationBound_3 K L p = F.restrictNormal L := by
    rw [← hPEqIdeal]
    exact valuationBoundIdentity_9 hPowEqCast P'' hAlgebraMapIdentity_121 _ hSubmoduleLeM
  refine ⟨g, ?_, ?_⟩
  · rw [idealEqUnder P, powEqValuationBound_2 ψ hpmImpl hp0, hValuationBoundEqRestrictNormal, constantHImpl]
    have h3 : (F ^ P.inertiaDeg (𝓞 K)).restrictNormal L =
        (F.restrictNormal L) ^ P.inertiaDeg (𝓞 K) :=
      map_pow (AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L) F _
    rw [h3, map_pow, Units.val_pow_eq_pow_val]
  · have hQP' : ((Q : ℕ) : 𝓞 L') ∉ P' := by
      intro h
      apply hPQ
      rw [← hUnderEqIdeal_3, Ideal.under, Ideal.mem_comap, map_natCast]
      exact h
    rw [idealIdentity_15 g P' hg hζ hQP', hUnderEqIdeal_3]

theorem idealEqRestrictScalars {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] [IsGalois E L']
    (hab : ∀ a b : Gal(L'/K), a * b = b * a) (ψ : Gal(L/K) →* ℂˣ) {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : ζ ^ Q = 1) {J : Ideal (𝓞 E)} (hJImpl : J ≠ ⊥)
    (isCoprimeIdeal_4 : IsCoprime J (Ideal.span {(Q : 𝓞 E)}))
    (idealInProof_74 : ∀ P : Ideal (𝓞 E), P.IsMaximal → J ≤ P → ¬ IdealIsMaximalCondition K L' (P.under (𝓞 K))) :
    ∃ g : Gal(L'/E), uniqueFactorizationMonoidInProof_2 K L ψ (Ideal.relNorm (𝓞 K) J) =
      ψ ((g.restrictScalars K).restrictNormal L) ∧ g • ζ = ζ ^ Ideal.absNorm J := by
  revert hJImpl isCoprimeIdeal_4 idealInProof_74
  refine UniqueFactorizationMonoid.induction_on_prime J ?_ ?_ ?_
  · intro hJImpl
    exact absurd Ideal.zero_eq_bot hJImpl
  · intro x hx _ _ _
    rw [Ideal.isUnit_iff.mp hx]
    refine ⟨1, ?_, ?_⟩
    · rw [Ideal.relNorm_top, topEqOne]
      have h1 : ((1 : Gal(L'/E)).restrictScalars K).restrictNormal L = 1 :=
        map_one ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L).comp
          (AlgEquiv.restrictScalarsHom (S := E) (A := L') K))
      rw [h1, map_one, Units.val_one]
    · rw [← Ideal.one_eq_top, map_one, pow_one, one_smul]
  · intro B P hB hP ih hJImpl isCoprimeIdeal_4 idealInProof_74
    have hP0 : P ≠ ⊥ := hP.ne_zero
    have hSubringGtMvPolynomial : P.IsMaximal := ((Ideal.prime_iff_isPrime hP0).mp hP).isMaximal hP0
    have hB0 : B ≠ ⊥ := hB
    have hPQ' : IsCoprime P (Ideal.span {(Q : 𝓞 E)}) := isCoprimeIdeal_4.of_mul_left_left
    have hIsCoprimeEqOfMulLeftRight : IsCoprime B (Ideal.span {(Q : 𝓞 E)}) := isCoprimeIdeal_4.of_mul_left_right
    have hPQ : ((Q : ℕ) : 𝓞 E) ∉ P := by
      intro h
      have h3 : P ⊔ Ideal.span {(Q : 𝓞 E)} = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hPQ'
      exact hSubringGtMvPolynomial.ne_top (top_le_iff.mp
        (h3 ▸ sup_le le_rfl ((Ideal.span_singleton_le_iff_mem P).mpr h)))
    have hUnderEqIdeal_5 : ¬ IdealIsMaximalCondition K L' (P.under (𝓞 K)) := idealInProof_74 P hSubringGtMvPolynomial Ideal.mul_le_left
    have hBBound_18 : ∀ R : Ideal (𝓞 E), R.IsMaximal → B ≤ R →
        ¬ IdealIsMaximalCondition K L' (R.under (𝓞 K)) :=
      fun R hR integerInProof_17 => idealInProof_74 R hR (le_trans Ideal.mul_le_right integerInProof_17)
    obtain ⟨g1, h1, h1Impl⟩ := idealEqRestrictScalars_2 hab ψ hζ P hSubringGtMvPolynomial hPQ hUnderEqIdeal_5
    obtain ⟨g2, h2, h2'⟩ := ih hB0 hIsCoprimeEqOfMulLeftRight hBBound_18
    refine ⟨g1 * g2, ?_, ?_⟩
    · have hnPImpl : Ideal.relNorm (𝓞 K) P ≠ ⊥ := fun h => hP0 (Ideal.relNorm_eq_bot_iff.mp h)
      have hnB : Ideal.relNorm (𝓞 K) B ≠ ⊥ := fun h => hB0 (Ideal.relNorm_eq_bot_iff.mp h)
      rw [map_mul, mulIdentity_87 ψ hnPImpl hnB, h1, h2]
      have h4 : ((g1 * g2).restrictScalars K).restrictNormal L =
          (g1.restrictScalars K).restrictNormal L * (g2.restrictScalars K).restrictNormal L :=
        map_mul ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L).comp
          (AlgEquiv.restrictScalarsHom (S := E) (A := L') K)) g1 g2
      rw [h4, map_mul, Units.val_mul]
    · rw [mul_smul, h2', smul_pow', h1Impl, map_mul, pow_mul]

end

end ArtinReciprocity

end DeductionImpl
