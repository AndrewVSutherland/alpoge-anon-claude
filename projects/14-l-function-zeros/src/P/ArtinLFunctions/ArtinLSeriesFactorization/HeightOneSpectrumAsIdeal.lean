module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.PrimeDiscr
public import P.ArtinLFunctions.ArtinLSeriesFactorization.GalFinitePrimesOver
public import P.ArtinLFunctions.ArtinLSeriesFactorization.CardIdentity
public import P.ArtinLFunctions.ArtinLSeriesFactorization.CardIdentity2

@[expose] public section

namespace ArtinLSeries.GalIsDedekindDomainTheory

open NumberField IsDedekindDomain AbsNormApplyCardQuotApplyTheory

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem heightOneSpectrumAsIdeal_3 {K : Type} [Field K] [NumberField K] [Algebra K M] [IsGalois K M]
    (φ : Gal(M/K) → ℂ) (p : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (hn : 1 ≤ n) :
    idealGalNcard (K := ℚ) (subtypeToMonoidHom (subgroupGal K M) (galInProof_3 φ)) p n / n =
      ∑ᶠ (vj : HeightOneSpectrum (𝓞 K) × ℕ)
        (_ : vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ n),
        idealGalNcard φ vj.1 vj.2 / vj.2 := by
  classical
  set X := idealGal (K := ℚ) (L := M) p n with hAlgebraMapEqEval
  have hFDivisibility : X.Finite := asIdealIsMaximal p n
  set H := subgroupGal K M
  let g : Gal(M/ℚ) → ℂ := fun σ => if h : σ ∈ H then galInProof_3 φ ⟨σ, h⟩ else 0
  set S := {vj : HeightOneSpectrum (𝓞 K) × ℕ |
    vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
      Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ n} with hSdef
  have hSfLeMul : S.Finite := by
    refine ((heightOneSpectrumEqAsIdeal_3 K p).prod (Set.finite_Iic (Ideal.absNorm p.asIdeal ^ n))).subset ?_
    rintro ⟨v, j⟩ ⟨hvImpl, -, hN⟩
    refine ⟨hvImpl, ?_⟩
    change j ≤ Ideal.absNorm p.asIdeal ^ n
    rw [← hN]
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (idealBound_3 v) j)
  have hA : ∑ᶠ x ∈ X, subtypeToMonoidHom H (galInProof_3 φ) x.2 =
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * ∑ᶠ x ∈ X, g x.2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hFDivisibility, finsum_mem_eq_finite_toFinset_sum _ hFDivisibility]
    have key : ∀ τ : Gal(M/ℚ), ∑ x ∈ hFDivisibility.toFinset, g (τ⁻¹ * x.2 * τ) =
        ∑ x ∈ hFDivisibility.toFinset, g x.2 := by
      intro τ
      refine Finset.sum_nbij'
        (fun x => (x.1.comap (MulSemiringAction.toRingHom Gal(M/ℚ) (𝓞 M) τ), τ⁻¹ * x.2 * τ))
        (fun x => (x.1.comap (MulSemiringAction.toRingHom Gal(M/ℚ) (𝓞 M) τ⁻¹), τ * x.2 * τ⁻¹))
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Set.Finite.mem_toFinset] at hx ⊢
        simpa using starRingEndMemSubring hx τ⁻¹
      · intro x hx
        rw [Set.Finite.mem_toFinset] at hx ⊢
        exact starRingEndMemSubring hx τ
      · intro x _
        refine Prod.ext ?_ ?_
        · ext y
          simp [Ideal.mem_comap]
        · simp [mul_assoc]
      · intro x _
        refine Prod.ext ?_ ?_
        · ext y
          simp [Ideal.mem_comap]
        · simp [mul_assoc]
      · intro x _
        rfl
    calc ∑ x ∈ hFDivisibility.toFinset, subtypeToMonoidHom H (galInProof_3 φ) x.2
        = ∑ x ∈ hFDivisibility.toFinset, (Nat.card H : ℂ)⁻¹ * ∑ τ : Gal(M/ℚ), g (τ⁻¹ * x.2 * τ) := rfl
      _ = (Nat.card H : ℂ)⁻¹ * ∑ τ : Gal(M/ℚ), ∑ x ∈ hFDivisibility.toFinset, g (τ⁻¹ * x.2 * τ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (Nat.card H : ℂ)⁻¹ * ∑ sumLeSum : Gal(M/ℚ), ∑ x ∈ hFDivisibility.toFinset, g x.2 := by
        simp_rw [key]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hC : ∀ vj ∈ S, ((idealGal (L := M) vj.1 vj.2).ncard : ℂ)⁻¹ * (vj.2 : ℂ)⁻¹ =
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * (X.ncard : ℂ)⁻¹ * (n : ℂ)⁻¹ := by
    rintro ⟨v, j⟩ ⟨hvImpl, hj, hN⟩
    dsimp only at hvImpl hj hN ⊢
    haveI := v.isPrime
    obtain ⟨Q, -, hQ, hEvalIdentity_22⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 M) v.asIdeal ⊥
      (Ideal.comap_bot_le_of_injective _ (RingOfIntegers.algebraMap.injective (K := K) (L := M)))
    have comapAlgebraMap_11 : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal := hEvalIdentity_22
    have hQp : Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal := by
      rw [← algebraMapIdentity_166 (K := K) (M := M), ← Ideal.comap_comap, comapAlgebraMap_11, hvImpl]
    have h1 := cardIdentity_74 (K := K) (L := M) v j Q hQ comapAlgebraMap_11
    have h2 := cardIdentity_74 (K := ℚ) (L := M) p n Q hQ hQp
    rw [cardEqIdeal_3] at h1 h2
    rw [← hAlgebraMapEqEval] at h2
    set a := Ideal.absNorm p.asIdeal
    set b := Ideal.absNorm v.asIdeal
    set c := Nat.card (𝓞 M ⧸ Q)
    set A := (idealGal (L := M) v j).ncard
    set x := X.ncard
    set addSubmonoidInProof_2 := Module.finrank K M
    set d := Module.finrank ℚ M
    have ha : 2 ≤ a := idealBound_3 p
    have hd : 0 < d := Module.finrank_pos
    have hx : x ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at h2
      have : 2 ^ d ≤ a ^ d := Nat.pow_le_pow_left ha d
      have : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      omega
    have key : n * x * addSubmonoidInProof_2 = d * A * j := by
      apply Nat.pow_right_injective ha
      dsimp only
      calc a ^ (n * x * addSubmonoidInProof_2) = (a ^ n) ^ (x * addSubmonoidInProof_2) := by rw [← pow_mul, mul_assoc]
        _ = (b ^ addSubmonoidInProof_2) ^ (j * x) := by rw [← hN, ← pow_mul,    ← pow_mul]; ring_nf
        _ = (c ^ x) ^ (A * j) := by rw [h1, ← pow_mul, ←          pow_mul]; ring_nf
        _ = a ^ (d * A * j) := by rw [← h2, ← pow_mul, mul_assoc]
    have hFinrankLeFactorial : 0 < addSubmonoidInProof_2 := Module.finrank_pos
    have hA0Impl : A ≠ 0 := by
      intro h0; rw [h0] at key; simp at key; omega
    have hj0 : j ≠ 0 := by omega
    rw [cardEqFinrank_8, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    have hAddSubmonoidEqKey : (n : ℂ) * x * addSubmonoidInProof_2 = d * A * j := by exact_mod_cast key
    have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h2 : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have h3 : (addSubmonoidInProof_2 : ℂ) ≠ 0 := by exact_mod_cast hFinrankLeFactorial.ne'
    have h4 : (A : ℂ) ≠ 0 := by exact_mod_cast hA0Impl
    have h5 : (j : ℂ) ≠ 0 := by exact_mod_cast hj0
    rw [← mul_inv, eq_comm, mul_inv_eq_iff_eq_mul₀ h1, mul_inv_eq_iff_eq_mul₀ h2, inv_mul_eq_iff_eq_mul₀ h3]
    rw [eq_comm, ← sub_eq_zero]
    have h6Impl : (A : ℂ) * j ≠ 0 := mul_ne_zero h4 h5
    field_simp
    linear_combination hAddSubmonoidEqKey
  have hD : ∑ᶠ x ∈ X, g x.2 = ∑ᶠ vj ∈ S, ∑ᶠ y ∈ idealGal (L := M) vj.1 vj.2, φ y.2 := by
    have argInProof_12 : ∀ vj : HeightOneSpectrum (𝓞 K) × ℕ,
        (idealGal (L := M) vj.1 vj.2).Finite := fun vj => asIdealIsMaximal _ _
    rw [finsum_mem_eq_finite_toFinset_sum _ hFDivisibility, finsum_mem_eq_finite_toFinset_sum _ hSfLeMul]
    rw [Finset.sum_congr rfl fun vj _ => finsum_mem_eq_finite_toFinset_sum _ (argInProof_12 vj)]
    rw [Finset.sum_sigma', ← Finset.sum_filter_of_ne (p := fun x => x.2 ∈ H)
      (fun x _ hx => by by_contra h; exact hx (dif_neg h))]
    symm
    refine Finset.sum_bij (fun z _ => (z.2.1, galInProof_6 z.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ hz
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hz
      obtain ⟨⟨hvImpl, -, hN⟩, hQ, comapAlgebraMap_11, hf⟩ := hz
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨hQ, ?_, fun y => ?_⟩, galMembership h⟩
      · change Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal
        rw [← algebraMapIdentity_166 (K := K) (M := M), ← Ideal.comap_comap, comapAlgebraMap_11, hvImpl]
      · rw [galIdentity_2, cardEqIdeal_3, ← hN, ← cardEqIdeal_3]
        exact hf y
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ hz ⟨⟨v', j'⟩, ⟨Q', h'⟩⟩ hz' he
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hz hz'
      obtain ⟨⟨-, -, hN⟩, -, comapAlgebraMap_11, -⟩ := hz
      obtain ⟨⟨-, -, hN'⟩, -, hEvalIdentity_22, -⟩ := hz'
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have hh : h = h' := AlgEquiv.ext fun y => congrArg (fun σ : Gal(M/ℚ) => σ y) he
      have hvv : v = v' := HeightOneSpectrum.ext (comapAlgebraMap_11.symm.trans hEvalIdentity_22)
      subst hh hvv
      have hjj : j = j' := Nat.pow_right_injective (idealBound_3 v) (hN.trans hN'.symm)
      subst hjj
      rfl
    · rintro ⟨Q, σ⟩ hx
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
      obtain ⟨⟨hQ, hQp, hf⟩, hσ⟩ := hx
      have hNeInProof : Q.comap (algebraMap (𝓞 K) (𝓞 M)) ≠ ⊥ := by
        intro hbot
        apply p.ne_bot
        change Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal at hQp
        rw [← hQp, ← algebraMapIdentity_166 (K := K) (M := M), ← Ideal.comap_comap, hbot]
        exact Ideal.comap_bot_of_injective _ (RingOfIntegers.algebraMap.injective ℚ K)
      let v : HeightOneSpectrum (𝓞 K) := ⟨Q.comap (algebraMap (𝓞 K) (𝓞 M)), Ideal.IsPrime.comap _, hNeInProof⟩
      have hvp : v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal := by
        change (Q.comap _).comap _ = _
        rw [Ideal.comap_comap, algebraMapIdentity_166 (K := K) (M := M)]
        exact hQp
      have hfix : ∀ z : 𝓞 K, z ^ (Nat.card (𝓞 ℚ ⧸ p.asIdeal) ^ n) - z ∈ v.asIdeal := by
        intro z
        change algebraMap (𝓞 K) (𝓞 M) _ ∈ Q
        have h1 := hf (algebraMap (𝓞 K) (𝓞 M) z)
        have h2 : σ • algebraMap (𝓞 K) (𝓞 M) z = algebraMap (𝓞 K) (𝓞 M) z :=
          RingOfIntegers.ext (hσ (z : K))
        rw [h2] at h1
        rw [map_sub, map_pow, ← neg_sub]
        exact Q.neg_mem_iff.mpr h1
      obtain ⟨j, hj⟩ := cardIdentity_113 v p hvp n hfix
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          rw [pow_zero, cardEqIdeal_3] at hj
          have h2 : 2 ≤ Ideal.absNorm p.asIdeal ^ n :=
            (idealBound_3 p).trans (Nat.le_self_pow (by omega) _)
          omega
        · exact h0
      refine ⟨⟨(v, j), (Q, galInProof_4 ⟨σ, hσ⟩)⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
        refine ⟨⟨hvp, hj1, ?_⟩, hQ, rfl, fun y => ?_⟩
        · rw [← cardEqIdeal_3, ← cardEqIdeal_3]
          exact hj
        · rw [galIdentity_4, hj]
          exact hf y
      · exact Prod.ext rfl (galEqG ⟨σ, hσ⟩)
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ -
      change φ h = (if h' : galInProof_6 h ∈ H then galInProof_3 φ ⟨galInProof_6 h, h'⟩ else 0)
      rw [dif_pos (galMembership h)]
      exact (congrArg φ (galEqH h)).symm
  change idealGalNcard (K := ℚ) (subtypeToMonoidHom H (galInProof_3 φ)) p n / n = ∑ᶠ vj ∈ S, idealGalNcard φ vj.1 vj.2 / vj.2
  have hR : ∑ᶠ vj ∈ S, idealGalNcard φ vj.1 vj.2 / vj.2 = ∑ᶠ vj ∈ S,
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * (X.ncard : ℂ)⁻¹ * (n : ℂ)⁻¹ *
        ∑ᶠ y ∈ idealGal (L := M) vj.1 vj.2, φ y.2 := by
    refine finsum_mem_congr rfl fun vj hvj => ?_
    rw [← hC vj hvj, idealGalNcard]
    ring
  rw [hR, ← mul_finsum_mem, ← hD, idealGalNcard, hA]
  ring

end ArtinLSeries.GalIsDedekindDomainTheory
