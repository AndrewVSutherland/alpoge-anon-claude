module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.CardIdealEqFinrank
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.SurjectiveEqIdeal

@[expose] public section

namespace ZeroFreeHalfPlane

open Real Filter NumberField

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

omit [IsGalois ℚ L] in
theorem idealEqDiscr {P : ℕ} (hP : P ∈ identityFrobeniusPrimes L) {𝔓 : Ideal (𝓞 L)}
    (hIdealMembership : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) :
    Ideal.absNorm 𝔓 = P ∧ ¬ (P : ℤ) ∣ discr L := by
  obtain ⟨hPp, h1⟩ := hP
  unfold frobeniusWeight at h1
  split_ifs at h1 with hc
  swap
  · exact absurd h1 zero_ne_one
  refine ⟨?_, hc.2⟩
  have hB : Finite {Q : Ideal (𝓞 L) // Q ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} :=
    (idealSpan_7 (L := L) P).to_subtype
  have hNeInProof : (Nat.card {Q : Ideal (𝓞 L) // Q ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} : ℝ) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at h1
    exact zero_ne_one h1
  rw [div_eq_one_iff_eq hNeInProof, Nat.cast_inj] at h1
  let f : {Q : Ideal (𝓞 L) // Q ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧
      IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) Q} →
      {Q : Ideal (𝓞 L) // Q ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} := fun Q => ⟨Q.1, Q.2.1⟩
  have hf : Function.Injective f := fun a b hab => Subtype.ext (by
    have := congrArg (fun Q => Q.1) hab
    simpa [f] using this)
  obtain ⟨a, ha⟩ := (hf.bijective_of_nat_card_le h1.ge).2 ⟨𝔓, hIdealMembership⟩
  have ha' : a.1 = 𝔓 := congrArg Subtype.val ha
  have hF := a.2.2
  rw [ha'] at hF
  exact (isArithFrobAtIffAbsNorm hPp hIdealMembership).1 hF

omit [IsGalois ℚ L] in
theorem ringHomIdentity_3 {P : ℕ} [hPf : Fact P.Prime] {𝔓 : Ideal (𝓞 L)}
    (hIdealMembership : 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) :
    ∃ ι : 𝓞 L →+* AlgebraicClosure (ZMod P), RingHom.ker ι = 𝔓 := by
  have hP := hPf.out
  have hmax := isMaximalInProof hP hIdealMembership
  have := finiteQuotientOfFreeOfNeBotInProof hP hIdealMembership
  let := Ideal.Quotient.field 𝔓
  have hMvPolynomialIdentity_4 : ((P : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have := hIdealMembership.2
    have h := Ideal.over_def 𝔓 (Ideal.span {(P : ℤ)})
    have hm : (P : ℤ) ∈ 𝔓.under ℤ := by rw [← h]; exact Ideal.subset_span rfl
    simpa [Ideal.under, Ideal.mem_comap] using hm
  have : CharP (𝓞 L ⧸ 𝔓) P := by
    refine (CharP.charP_iff_prime_eq_zero hP).2 ?_
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]
    simpa using hMvPolynomialIdentity_4
  let := ZMod.algebra (𝓞 L ⧸ 𝔓) P
  have : Module.Finite (ZMod P) (𝓞 L ⧸ 𝔓) := Module.Finite.of_finite
  let j := IsAlgClosed.lift (R := ZMod P) (S := 𝓞 L ⧸ 𝔓) (M := AlgebraicClosure (ZMod P))
  refine ⟨j.toRingHom.comp (Ideal.Quotient.mk 𝔓), ?_⟩
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _ j.toRingHom.injective,
    Ideal.Quotient.eq_zero_iff_mem]

theorem primeDiscrEqCard {P : ℕ} [Fact P.Prime] (hd : ¬ (P : ℤ) ∣ discr L)
    (σ : L ≃ₐ[ℚ] L) :
    frobeniusWeight L σ P =
      (Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P} : ℝ) /
        Module.finrank ℚ L := by
  classical
  have hP : P.Prime := Fact.out
  let isoInProof_2 := (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)
  let T := {Q : Ideal (𝓞 L) // Q ∈ isoInProof_2 ∧ IsArithFrobAt ℤ σ Q}
  let S := {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P}
  have hkerImpl : ∀ ι : 𝓞 L →+* AlgebraicClosure (ZMod P), RingHom.ker ι ∈ isoInProof_2 := fun ι =>
    ⟨(ZeroFreeHalfPlane.Field.ringHomKer_2 P ι).1.isPrime, (ZeroFreeHalfPlane.Field.ringHomKer_2 P ι).2⟩
  let g : S → T := fun ι =>
    ⟨RingHom.ker ι.1, hkerImpl ι.1, (ZeroFreeHalfPlane.Field.powIffIsArithFrobAt P ι.1 σ).1 ι.2⟩
  have hSLeUniv : ∀ Q : T, Nat.card {ι : S // g ι = Q} = Q.1.inertiaDeg ℤ ∧
      Finite {ι : S // g ι = Q} := by
    intro Q
    obtain ⟨ι₀, hInjectiveEqAlgebraMap_2⟩ := ringHomIdentity_3 (L := L) Q.2.1
    let e : {ι : S // g ι = Q} ≃
        {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = RingHom.ker ι₀} :=
      { toFun := fun ι => ⟨ι.1.1, by
          have h := congrArg Subtype.val ι.2
          simp only [g] at h
          change RingHom.ker ι.1.1 = RingHom.ker ι₀
          rw [h, hInjectiveEqAlgebraMap_2]⟩
        invFun := fun ι => ⟨⟨ι.1, (ZeroFreeHalfPlane.Field.powIffIsArithFrobAt P ι.1 σ).2 (by
            have h : RingHom.ker ι.1 = Q.1 := by rw [ι.2, hInjectiveEqAlgebraMap_2]
            rw [h]; exact Q.2.2)⟩, Subtype.ext (by
            change RingHom.ker ι.1 = Q.1
            rw [ι.2, hInjectiveEqAlgebraMap_2])⟩
        left_inv := fun ι => rfl
        right_inv := fun ι => rfl }
    have hinj := ZeroFreeHalfPlane.Field.injectiveGtIterateFrobenius P ι₀
    have hsetImpl := ZeroFreeHalfPlane.Field.algebraicClosureEqRange P ι₀
    have hcard : Nat.card {ι : S // g ι = Q} = Q.1.inertiaDeg ℤ := by
      rw [Nat.card_congr e, hsetImpl, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card,
        Fintype.card_fin, hInjectiveEqAlgebraMap_2]
    refine ⟨hcard, ?_⟩
    have : Finite (Set.range (fun i : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) =>
        (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).comp ι₀)) := Set.finite_range _
    rw [← hsetImpl] at this
    exact Finite.of_equiv _ e.symm
  have hTfin : Finite T :=
    ((idealSpan_7 (L := L) P).subset fun Q hQ => hQ.1).to_subtype
  have : Fintype T := Fintype.ofFinite T
  have : ∀ Q : T, Finite {ι : S // g ι = Q} := fun Q => (hSLeUniv Q).2
  have hS : Nat.card S = ∑ Q : T, Q.1.inertiaDeg ℤ := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
    exact Finset.sum_congr rfl fun Q _ => (hSLeUniv Q).1
  have hg : ∀ Q : T, Nat.card {Q : Ideal (𝓞 L) // Q ∈ isoInProof_2} * Q.1.inertiaDeg ℤ =
      Module.finrank ℚ L := fun Q => cardEqFinrank_7 hP hd Q.2.1
  have hmul : Nat.card S * Nat.card {Q : Ideal (𝓞 L) // Q ∈ isoInProof_2} =
      Nat.card T * Module.finrank ℚ L := by
    rw [hS, Finset.sum_mul]
    calc ∑ Q : T, Q.1.inertiaDeg ℤ * Nat.card {Q : Ideal (𝓞 L) // Q ∈ isoInProof_2}
        = ∑ _Q : T, Module.finrank ℚ L :=
          Finset.sum_congr rfl fun Q _ => by rw [mul_comm]; exact hg Q
      _ = Nat.card T * Module.finrank ℚ L := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hB : (Nat.card {Q : Ideal (𝓞 L) // Q ∈ isoInProof_2} : ℝ) ≠ 0 := by
    exact_mod_cast cardNeZero_5 hP
  have hd0Impl : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  unfold frobeniusWeight
  simp only [hP, hd, not_false_eq_true, and_self, ↓reduceIte]
  rw [div_eq_div_iff hB hd0Impl]
  exact_mod_cast (by rw [mul_comm (Nat.card T)] at hmul; linarith [hmul] : _ = _)

end ZeroFreeHalfPlane
