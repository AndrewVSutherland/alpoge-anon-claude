module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord

@[expose] public section

noncomputable section

open scoped NumberField BigOperators

namespace ArtinLSeries.InertiaDegInInertiaDegInEqInertiaTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

section Count

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (P : ℕ) [hP : Fact P.Prime]

omit [IsGalois ℚ L] in
theorem cardEqInertiaDeg_2 (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] [𝔓.LiesOver (Ideal.span {(P : ℤ)})] :
    Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓} = 𝔓.inertiaDeg ℤ := by
  have hMvPolynomialIdentity_4 : ((P : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have h : (P : ℤ) ∈ 𝔓.under ℤ := by
      rw [← Ideal.over_def 𝔓 (Ideal.span {(P : ℤ)})]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using h
  have hNeInProof : 𝔓 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at hMvPolynomialIdentity_4
    exact hP.out.ne_zero (by exact_mod_cast hMvPolynomialIdentity_4)
  have : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hNeInProof
  obtain ⟨ι₀, rfl⟩ := ringHomIdentity_3 P 𝔓 (by exact_mod_cast hMvPolynomialIdentity_4)
  change Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = RingHom.ker ι₀} = _
  rw [algebraicClosureEqRange, Nat.card_range_of_injective (injectiveGtIterateFrobenius P ι₀),
    Nat.card_fin]

theorem cardIdentity_198 (PrImpl : Ideal (𝓞 L) → Prop) :
    Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // PrImpl (RingHom.ker ι)} =
      Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ PrImpl 𝔓} *
        (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
  classical
  let e : {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // PrImpl (RingHom.ker ι)} ≃
      Σ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ PrImpl 𝔓},
        {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓.1} :=
    { toFun := fun ι => ⟨⟨RingHom.ker ι.1, ⟨(ringHomKer_2 P ι.1).1.isPrime,
          (ringHomKer_2 P ι.1).2⟩, ι.2⟩, ι.1, rfl⟩
      invFun := fun x => ⟨x.2.1, by rw [x.2.2]; exact x.1.2.2⟩
      left_inv := fun ι => rfl
      right_inv := fun x => by
        obtain ⟨⟨𝔓, hIdealMembership, primeInProof_32⟩, ⟨ι, hι⟩⟩ := x
        cases hι
        rfl }
  have : Finite ((Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) := inferInstance
  have : Finite {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ PrImpl 𝔓} :=
    Finite.of_injective (fun 𝔓 => (⟨𝔓.1, 𝔓.2.1⟩ : (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)))
      (fun a b h => Subtype.ext
        (congrArg (fun x : (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) => x.1) h))
  have : Fintype {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ PrImpl 𝔓} :=
    Fintype.ofFinite _
  have hfin : ∀ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ PrImpl 𝔓},
      Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓.1} =
        (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
    intro 𝔓
    have : 𝔓.1.IsPrime := 𝔓.2.1.1
    have : 𝔓.1.LiesOver (Ideal.span {(P : ℤ)}) := 𝔓.2.1.2
    rw [cardEqInertiaDeg_2 L P 𝔓.1,
      Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(P : ℤ)}) 𝔓.1 Gal(L/ℚ)]
  have : ∀ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ PrImpl 𝔓},
      Finite {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓.1} := by
    intro 𝔓
    have : 𝔓.1.IsPrime := 𝔓.2.1.1
    have : 𝔓.1.LiesOver (Ideal.span {(P : ℤ)}) := 𝔓.2.1.2
    refine Nat.finite_of_card_ne_zero ?_
    rw [cardEqInertiaDeg_2 L P 𝔓.1]
    exact (Ideal.inertiaDeg_pos 𝔓.1 ℤ).ne'
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl (fun 𝔓 _ => hfin 𝔓), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

variable {L P}

def powIdentity_408 (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) : L ≃ₐ[ℚ] L :=
  (powIdentity_36 P hd ι).exists.choose

theorem powIdentityEqPow (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    ∀ x : 𝓞 L, ι (powIdentity_408 hd ι • x) = ι x ^ P :=
  (powIdentity_36 P hd ι).exists.choose_spec

theorem powIdentityIdentity_8 (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P))
    (σ : L ≃ₐ[ℚ] L) (h : ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P) : σ = powIdentity_408 hd ι :=
  (powIdentity_36 P hd ι).unique h (powIdentityEqPow hd ι)

theorem powIdentityIffIsArithFrobAt (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P))
    (c : L ≃ₐ[ℚ] L) : powIdentity_408 hd ι = c ↔ IsArithFrobAt ℤ c (RingHom.ker ι) := by
  constructor
  · rintro rfl
    exact (powIffIsArithFrobAt P ι _).1 (powIdentityEqPow hd ι)
  · intro h
    exact (powIdentityIdentity_8 hd ι c ((powIffIsArithFrobAt P ι c).2 h)).symm

theorem algebraicClosureEqFinrank (hd : ¬ (P : ℤ) ∣ NumberField.discr L) [Fintype (𝓞 L →+* AlgebraicClosure (ZMod P))]
    (F : (L ≃ₐ[ℚ] L) → ℝ) :
    ∑ ι : 𝓞 L →+* AlgebraicClosure (ZMod P), F (powIdentity_408 hd ι) =
      (Module.finrank ℚ L : ℝ) * ∑ c, frobeniusWeight L c P * F c := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (powIdentity_408 hd) (fun ι => F (powIdentity_408 hd ι)), Finset.mul_sum]
  have coeffInProof_52 : Module.finrank ℚ L =
      Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} *
        (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
    rw [← cardEqFinrank_2 (L := L) P hd,
      ← Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : 𝓞 L →+* AlgebraicClosure (ZMod P) => True)
        (fun _ => trivial)), cardIdentity_198 L P (fun _ => True)]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => by simp))
  have hd0Impl : (Module.finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsum : ∑ ι ∈ Finset.univ with powIdentity_408 hd ι = c, F (powIdentity_408 hd ι) =
      ((Finset.univ.filter fun ι => powIdentity_408 hd ι = c).card : ℝ) * F c := by
    rw [Finset.sum_congr rfl (fun ι hι => by rw [(Finset.mem_filter.1 hι).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [hsum]
  have hcard : (Finset.univ.filter fun ι => powIdentity_408 hd ι = c).card =
      Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ c 𝔓} * (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
    rw [← cardIdentity_198 L P (fun 𝔓 => IsArithFrobAt ℤ c 𝔓), ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun ι => powIdentityIffIsArithFrobAt hd ι c))
  rw [hcard, frobeniusWeight, ite_eq_left_of_eq_true _ _ (eq_true ⟨hP.out, hd⟩)]
  have hg : (Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} : ℝ) ≠ 0 := by
    intro h0
    apply hd0Impl
    rw [coeffInProof_52, Nat.cast_mul, h0, zero_mul]
  rw [coeffInProof_52]
  push_cast
  field_simp

end Count

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def haveIPrime_4 (q : valuationSubringInProof L) : L ≃ₐ[ℚ] L :=
  haveI : Fact (q.1.P : ℕ).Prime := ⟨q.1.P.2⟩
  powIdentity_408 q.2 q.1.ι

theorem haveIPrimeIdentity_2 (q : valuationSubringInProof L) (σ : L ≃ₐ[ℚ] L) (h : ∀ x : 𝓞 L, q.1.ι (σ • x) = q.1.ι x ^ (q.1.P : ℕ)) :
    σ = haveIPrime_4 q :=
  haveI : Fact (q.1.P : ℕ).Prime := ⟨q.1.P.2⟩
  powIdentityIdentity_8 q.2 q.1.ι σ h

end ArtinLSeries.InertiaDegInInertiaDegInEqInertiaTheory
