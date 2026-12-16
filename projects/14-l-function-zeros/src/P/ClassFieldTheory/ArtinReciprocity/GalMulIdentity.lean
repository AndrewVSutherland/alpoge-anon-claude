import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.QuotientCarrier
import P.ClassFieldTheory.ArtinReciprocity.PrimeEqMul
import P.ClassFieldTheory.ArtinReciprocity.ExistsNumberFieldIsGalois
import P.ClassFieldTheory.ArtinReciprocity.ExistsNumberFieldIsGalois2
import P.ClassFieldTheory.ArtinReciprocity.RestrictNormalEqPow
import P.ClassFieldTheory.ArtinReciprocity.IsMaximalEqPow
import P.ClassFieldTheory.ArtinReciprocity.GalMapMul

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma mulIdentity_894 {G : Type} [Group G] [Finite G] (ψ : G →* ℂˣ)
    (hψ : Function.Injective ψ) (a b : G) : a * b = b * a := by
  have := isCyclicInProof ψ hψ
  let : CommGroup G := IsCyclic.commGroup
  exact mul_comm a b

private lemma powIdentity_816 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {g : Gal(M/K)} {ζ : 𝓞 M} {e : ℕ} (h : g • ζ = ζ ^ e) (k : ℕ) :
    (g ^ k) • ζ = ζ ^ (e ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, h, smul_pow', ih, ← pow_mul, pow_succ]

private lemma isOfFinOrderIsOfFinOrderIffPowEq_5 {R : Type} [CommRing R] {ζ : R} {Q a b : ℕ}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (h : ζ ^ a = ζ ^ b) : a ≡ b [MOD Q] := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq.1 h

private lemma powIdentity_492 {G : Type} [Monoid G] {y : G} {n k l : ℕ} (hn : 0 < n)
    (h : y ^ n = 1) (existsDenCast : k ≡ l [MOD n]) : y ^ k = y ^ l := by
  have hfin : IsOfFinOrder y := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h⟩
  exact hfin.pow_eq_pow_iff_modEq.2 (existsDenCast.of_dvd (orderOf_dvd_of_pow_eq_one h))

private lemma idealBound_3 {K : Type} [Field K] [NumberField K] {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) : 2 ≤ Ideal.absNorm p := by
  have hbot : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h0 : Ideal.absNorm p ≠ 0 := fun h => hbot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm p ≠ 1 := fun h => hp.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

private lemma pNotMem_4 {K : Type} [Field K] [NumberField K] {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) {Q : ℕ} (hQ : Q.Prime) (hlt : Ideal.absNorm p < Q) : (Q : 𝓞 K) ∉ p := by
  intro h
  have h2 := idealBound_3 hp
  have hnd : ¬ Q ∣ Ideal.absNorm p := fun hd => by
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hc : Nat.Coprime Q (Ideal.absNorm p) := (Nat.Prime.coprime_iff_not_dvd hQ).2 hnd
  obtain ⟨x, y, hxy⟩ := (Nat.isCoprime_iff_coprime.2 hc).map (Int.castRingHom (𝓞 K))
  simp only [eq_intCast, Int.cast_natCast] at hxy
  apply hp.ne_top
  rw [Ideal.eq_top_iff_one, ← hxy]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem p))

private lemma powIdentity_948 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {Q : ℕ} {ζ : 𝓞 M} (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (g : Gal(M/K)) :
    ∃ e : ℕ, g • ζ = ζ ^ e := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
  exact ⟨i, hi.symm⟩

private lemma mulIdentity_1096 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] (hab : ∀ a b : Gal(L/K), a * b = b * a) {Q₁ Q₂ : ℕ}
    {ζ₁ ζ₂ : 𝓞 M} (hζ₁ : IsPrimitiveRoot ζ₁ Q₁) (hζ₂ : IsPrimitiveRoot ζ₂ Q₂) (hQ₁ : 0 < Q₁)
    (hQ₂ : 0 < Q₂)
    (galInProof_11 : ∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) → g • ζ₁ = ζ₁ →
      g • ζ₂ = ζ₂ → g = 1) (a b : Gal(M/K)) : a * b = b * a := by
  have hz : ∀ {Q : ℕ} {ζ : 𝓞 M}, IsPrimitiveRoot ζ Q → 0 < Q →
      ((b * a)⁻¹ * (a * b)) • ζ = ζ := by
    intro Q ζ hζ hQ
    obtain ⟨e, he⟩ := powIdentity_948 (K := K) hζ hQ a
    obtain ⟨f, hf⟩ := powIdentity_948 (K := K) hζ hQ b
    have hc : (a * b) • ζ = (b * a) • ζ := by
      rw [mul_smul, mul_smul, hf, he, smul_pow', smul_pow', he, hf, ← pow_mul, ← pow_mul, mul_comm e f]
    rw [mul_smul, hc, inv_smul_smul]
  have hr : AlgEquiv.restrictNormalHom L ((b * a)⁻¹ * (a * b)) = 1 := by
    rw [map_mul, map_inv, map_mul, map_mul, hab (AlgEquiv.restrictNormalHom L a), inv_mul_cancel]
  have hL : ∀ x : L, ((b * a)⁻¹ * (a * b)) (algebraMap L M x) = algebraMap L M x := by
    intro x
    rw [← AlgEquiv.restrictNormal_commutes]
    change algebraMap L M ((AlgEquiv.restrictNormalHom L ((b * a)⁻¹ * (a * b))) x) = _
    rw [hr, AlgEquiv.one_apply]
  exact (inv_mul_eq_one.1 (galInProof_11 _ hL (hz hζ₁ hQ₁) (hz hζ₂ hQ₂))).symm

open AlgebraMapCondition_5 in
private lemma powEqOne_65 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (m : Ideal (𝓞 K)) {n : ℕ} (hcard : Nat.card (QuotientCarrier K L m) = n)
    (hn : 0 < n) (x : QuotientCarrier K L m) : x ^ n = 1 := by
  have : Finite (QuotientCarrier K L m) := Nat.finite_of_card_ne_zero (by omega)
  have := isCancelMulQuotientCarrier K L m
  have hfin : ∀ y : QuotientCarrier K L m, IsOfFinOrder y := by
    intro y
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (α := ℕ) (fun k => y ^ k)
    rw [isOfFinOrder_iff_pow_eq_one]
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨j - i, by omega, ?_⟩
      have h' : y ^ i * y ^ (j - i) = y ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
        exact h.symm
      exact mul_left_cancel h'
    · refine ⟨i - j, by omega, ?_⟩
      have h' : y ^ j * y ^ (i - j) = y ^ j * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
        exact h
      exact mul_left_cancel h'
  have hbij : Function.Bijective (fun u : (QuotientCarrier K L m)ˣ => (u : QuotientCarrier K L m)) :=
    ⟨fun u v h => Units.ext h, fun y => ⟨(hfin y).isUnit.unit, (hfin y).isUnit.unit_spec⟩⟩
  have hc := Nat.card_eq_of_bijective _ hbij
  have hu := pow_card_eq_one' (x := (hfin x).isUnit.unit)
  rw [hc, hcard] at hu
  have hu' := congrArg Units.val hu
  rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at hu'

open AlgebraMapCondition_5 in
private lemma quotientCarrierIff {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)} (x y : submonoidIdeal K m) :
    IdealIsCoprimeCondition K L m x.1 y.1 ↔ (x : QuotientCarrier K L m) = y :=
  (Con.eq (conSubmonoidIdeal K L m)).symm

private lemma quotientIdentity_4 {M : Type} [Monoid M] (c : Con M) (x : M) (k : ℕ) :
    ((x ^ k : M) : c.Quotient) = (x : c.Quotient) ^ k :=
  map_pow c.mk' x k

theorem galMulIdentity (hH : NumberFieldDifferentiableCondition) (h₁ : NumberFieldIsGaloisCondition_5) (h₂ : NumberFieldIsGaloisCondition_10)
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (idealInProof_71 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K L p → m ≤ p)
    (hidx : cardQuotInProof K L m = Module.finrank K L) {p q₀ : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hq₀ : q₀.IsMaximal) (hpmImpl : IsCoprime p m) (isCoprimeInProof_30 : IsCoprime q₀ m)
    (hgen : orderOf (valuationBound_3 K L q₀) = Module.finrank K L) (a : ℕ)
    (ha : valuationBound_3 K L p = valuationBound_3 K L q₀ ^ a) : IdealIsCoprimeCondition K L m p (q₀ ^ a) := by
  classical
  have hPowEqCast : ∀ a b : Gal(L/K), a * b = b * a := mulIdentity_894 ψ hψ
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  have hN₀ := idealBound_3 hq₀
  have hNLeP := idealBound_3 hp
  obtain ⟨Q₁, hQ₁, hPowModOrderOf_13, hPowModOrderOf_9, j₁, -, hj₁⟩ := primeEqMul hN₀ hn
    (max (max (NumberField.discr L).natAbs (Ideal.absNorm q₀)) (max (Ideal.absNorm p) 2))
  obtain ⟨Q₂, hQ₂, hPowModOrderOf_8, hPowModOrderOf_11, j₂, -, hj₂⟩ := primeEqMul hNLeP hn
    (max (max (max (NumberField.discr L).natAbs (Ideal.absNorm q₀)) (max (Ideal.absNorm p) 2)) Q₁)
  simp only [max_lt_iff] at hPowModOrderOf_13 hPowModOrderOf_8
  obtain ⟨⟨hd₁, hPowModOrderOf_6⟩, hp₁, hPowModOrderOf_14⟩ := hPowModOrderOf_13
  obtain ⟨⟨⟨hd₂, hPowModOrderOf_15⟩, hp₂, hPowModOrderOf_5⟩, h12⟩ := hPowModOrderOf_8
  have hdisc : ∀ {Q : ℕ}, (NumberField.discr L).natAbs < Q → ¬ (Q : ℤ) ∣ NumberField.discr L := by
    intro Q hQ hdvd
    have h1 : Q ∣ (NumberField.discr L).natAbs := by simpa using Int.natAbs_dvd_natAbs.2 hdvd
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 (NumberField.discr_ne_zero L)) h1
    omega
  have hPowModOrderOf := pNotMem_4 hp hQ₁ hp₁
  have hPowModOrderOf_4 := pNotMem_4 hp hQ₂ hp₂
  have hPowModOrderOf_3 := pNotMem_4 hq₀ hQ₁ hPowModOrderOf_6
  have hPowModOrderOf_2 := pNotMem_4 hq₀ hQ₂ hPowModOrderOf_15
  obtain ⟨M, _, _, _, _, _, _, ζ₁, ζ₂, hζ₁, hζ₂, galInProof_11, hPowModOrderOf_12⟩ :=
    existsNumberFieldIsGalois_3 (K := K) (L := L) hQ₁ hQ₂
  have hMulIdentityIdentity_8 := mulIdentity_1096 hPowEqCast hζ₁ hζ₂ hQ₁.pos hQ₂.pos galInProof_11
  obtain ⟨g, hGLeSize, hg₁, hg₂⟩ := restrictNormalEqPow hζ₁ hζ₂ galInProof_11 hQ₁ hQ₂ (by omega)
    (hdisc hd₁) (hdisc hd₂) (valuationBound_3 K L q₀ ^ a) (Ideal.absNorm q₀ ^ a) (Ideal.absNorm p)
    (fun h => hPowModOrderOf_9 (hQ₁.dvd_of_dvd_pow h)) hPowModOrderOf_11
  have hAddBound_19 : ((Q₁ * Q₂ : ℕ) : 𝓞 K) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Nat.mul_ne_zero hQ₁.ne_zero hQ₂.ne_zero
  have hValuationSubringBound : m * Ideal.span {((Q₁ * Q₂ : ℕ) : 𝓞 K)} ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.1 h with h | h
    · exact hm h
    · exact hAddBound_19 (Ideal.span_singleton_eq_bot.1 h)
  obtain ⟨q, hq, hPowModOrderOf_7, hPowModOrderOf_10, u, hu, hfq⟩ := isMaximalEqPow hMulIdentityIdentity_8 g hValuationSubringBound
  rw [Ideal.isCoprime_iff_sup_eq] at hPowModOrderOf_7
  have hqm : IsCoprime q m := by
    rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff, ← hPowModOrderOf_7]
    exact sup_le_sup_left Ideal.mul_le_left _
  have hqQ : ∀ {Q : ℕ}, Q ∣ Q₁ * Q₂ → (Q : 𝓞 K) ∉ q := by
    intro Q hQ h
    apply hq.ne_top
    rw [eq_top_iff, ← hPowModOrderOf_7]
    refine sup_le le_rfl (le_trans Ideal.mul_le_right ?_)
    rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨c, hc⟩ := hQ
    rw [hc, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h
  have hDvdMulRightIdentity : (Q₁ : 𝓞 K) ∉ q := hqQ (dvd_mul_right _ _)
  have hDvdMulLeftIdentity : (Q₂ : 𝓞 K) ∉ q := hqQ (dvd_mul_left _ _)
  have hqL : ¬ IdealIsMaximalCondition K L q := by
    intro h
    apply hq.ne_top
    have h' := idealInProof_71 q hq h
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 h'] at hqm
    exact hqm
  obtain ⟨P, hPmax, hHPmaxIdeal_2⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) q
  have realInProof_31 : P.under (𝓞 K) = q := hHPmaxIdeal_2.over.symm
  have hFLeM_2 : IsArithFrobAt (𝓞 K) (valuationBound_3 K M q) P := isArithFrobAtValuationBound hMulIdentityIdentity_8 hq hPowModOrderOf_10 P realInProof_31
  have hZetaDistinct : ∀ {Q : ℕ} {ζ : 𝓞 M}, IsPrimitiveRoot ζ Q → (Q : 𝓞 K) ∉ q →
      valuationBound_3 K M q • ζ = ζ ^ Ideal.absNorm q := by
    intro Q ζ hζ hQ
    have hd : (Q : 𝓞 M) ∉ P := by
      intro h
      apply hQ
      rw [Ideal.mem_of_liesOver (P := P) (p := q)]
      simpa using h
    have := idealIdentity_15 (valuationBound_3 K M q) P hFLeM_2 hζ.pow_eq_one hd
    rwa [realInProof_31] at this
  have hres : ∀ (h : Gal(M/K)) (k : ℕ), (h ^ k).restrictNormal L = (h.restrictNormal L) ^ k :=
    fun h k => map_pow (AlgEquiv.restrictNormalHom L) h k
  have hValuationBoundIdentity_18 : valuationBound_3 K L q = valuationBound_3 K L q₀ ^ (a * u) := by
    have h1 := isArithFrobAtRestrictNormal (F := L) P (valuationBound_3 K M q) hFLeM_2
    have hunder : (P.under (𝓞 L)).under (𝓞 K) = q := by rw [Ideal.under_under, realInProof_31]
    have h2 := valuationBoundIdentity_9 hPowEqCast (P.under (𝓞 L))
      (inertiaEqBot hqL _ hunder) _ h1
    rw [hunder] at h2
    rw [h2, hfq, hres, hGLeSize, ← pow_mul]
  have hIdealEqBy_5 : Ideal.absNorm q ≡ Ideal.absNorm q₀ ^ (a * u) [MOD Q₁] := by
    have e : ζ₁ ^ Ideal.absNorm q = ζ₁ ^ ((Ideal.absNorm q₀ ^ a) ^ u) := by
      rw [← hZetaDistinct hζ₁ hDvdMulRightIdentity, hfq, powIdentity_816 hg₁ u]
    rw [pow_mul]
    exact isOfFinOrderIsOfFinOrderIffPowEq_5 hζ₁ hQ₁.pos e
  have hIdealEqBy_28 : Ideal.absNorm q ≡ Ideal.absNorm p ^ u [MOD Q₂] := by
    have e : ζ₂ ^ Ideal.absNorm q = ζ₂ ^ (Ideal.absNorm p ^ u) := by
      rw [← hZetaDistinct hζ₂ hDvdMulLeftIdentity, hfq, powIdentity_816 hg₂ u]
    exact isOfFinOrderIsOfFinOrderIffPowEq_5 hζ₂ hQ₂.pos e
  have hLogHeightIdentity_5 : IdealIsCoprimeCondition K L m q (q₀ ^ (a * u)) := by
    obtain ⟨L₁, _, _, _, _, _, _, ξ₁, latticeInProof_19, hf₁, hu₁⟩ :=
      existsNumberFieldIsGalois (K := K) (L := L) hQ₁
    refine galMapMul hH h₁ h₂ ψ hψ hQ₁ (by omega) latticeInProof_19 hf₁ hu₁ m hm idealInProof_71 hq hq₀ hqm
      isCoprimeInProof_30 hDvdMulRightIdentity hPowModOrderOf_3 (a * u) hValuationBoundIdentity_18 ?_ ?_
    · rw [← Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hIdealEqBy_5
    · rw [hgen, hj₁]
      exact Dvd.intro _ rfl
  have hr : 0 < orderOf g := orderOf_pos g
  obtain ⟨u', hu'⟩ : ∃ u' : ℕ, u * u' ≡ 1 [MOD orderOf g] := by
    by_cases hr1 : 1 < orderOf g
    · obtain ⟨u', -, h⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu hr1
      exact ⟨u', by rw [Nat.ModEq, h, Nat.mod_eq_of_lt hr1]⟩
    · have h1 : orderOf g = 1 := by omega
      exact ⟨0, by rw [h1]; exact Nat.modEq_one⟩
  have hAdjoinRootIdentity : orderOf (valuationBound_3 K L q₀ ^ a) ∣ orderOf g := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← hGLeSize, ← hres, pow_orderOf_eq_one]
    exact map_one (AlgEquiv.restrictNormalHom L)
  have key : (valuationBound_3 K L q₀ ^ a) ^ (u * u') = valuationBound_3 K L q₀ ^ a := by
    have e := pow_mod_orderOf (valuationBound_3 K L q₀ ^ a) (u * u')
    rw [show u * u' % orderOf (valuationBound_3 K L q₀ ^ a) = 1 % orderOf (valuationBound_3 K L q₀ ^ a) from
      hu'.of_dvd hAdjoinRootIdentity, pow_mod_orderOf, pow_one] at e
    exact e.symm
  have hPowIdentity_13 : valuationBound_3 K L p = valuationBound_3 K L q ^ u' := by
    rw [ha, hValuationBoundIdentity_18, ← pow_mul, mul_assoc, pow_mul, key]
  have hx : ((Ideal.absNorm p : ℕ) : ZMod Q₂) ^ orderOf g = 1 := by
    have e : ζ₂ ^ (Ideal.absNorm p ^ orderOf g) = ζ₂ ^ 1 := by
      rw [← powIdentity_816 hg₂, pow_orderOf_eq_one, one_smul, pow_one]
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (isOfFinOrderIsOfFinOrderIffPowEq_5 hζ₂ hQ₂.pos e)
    rwa [Nat.cast_pow, Nat.cast_one] at this
  have subringIdentity_59 := orderOf_dvd_of_pow_eq_one hx
  have hLogBound_45 : ((Ideal.absNorm q : ℕ) : ZMod Q₂) = ((Ideal.absNorm p : ℕ) : ZMod Q₂) ^ u := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hIdealEqBy_28
  have hRelNonnegIdentity : IdealIsCoprimeCondition K L m p (q ^ u') := by
    obtain ⟨L₂, _, _, _, _, _, _, ξ₂, latticeInProof_20, hf₂, hu₂⟩ :=
      existsNumberFieldIsGalois (K := K) (L := L) hQ₂
    refine galMapMul hH h₁ h₂ ψ hψ hQ₂ (by omega) latticeInProof_20 hf₂ hu₂ m hm idealInProof_71 hp hq hpmImpl hqm
      hPowModOrderOf_4 hDvdMulLeftIdentity u' hPowIdentity_13 ?_ ?_
    · rw [hLogBound_45, ← pow_mul]
      have e := pow_mod_orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) (u * u')
      rw [show u * u' % orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) =
        1 % orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) from hu'.of_dvd subringIdentity_59, pow_mod_orderOf,
        pow_one] at e
      exact e
    · rw [hLogBound_45, hValuationBoundIdentity_18]
      refine (orderOf_pow_dvd _).trans ?_
      rw [hgen]
      refine (Dvd.intro _ hj₂.symm).trans ?_
      have hcoImpl : Nat.Coprime (orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂)) u :=
        Nat.Coprime.coprime_dvd_left subringIdentity_59 hu.symm
      apply hcoImpl.dvd_of_dvd_mul_left
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul, pow_orderOf_eq_one]
  have hcard : Nat.card (AlgebraMapCondition_5.QuotientCarrier K L m) = Module.finrank K L :=
    (AlgebraMapCondition_5.cardIdentity_23 K L m).trans hidx
  have hIdealIsMaximal : ∀ {I : Ideal (𝓞 K)}, I.IsMaximal → IsCoprime I m →
      I ∈ AlgebraMapCondition_5.submonoidIdeal K m :=
    fun hI hIm => ⟨Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField K), hIm⟩
  let X₀ : AlgebraMapCondition_5.submonoidIdeal K m := ⟨q₀, hIdealIsMaximal hq₀ isCoprimeInProof_30⟩
  let submoduleZMod_71 : AlgebraMapCondition_5.submonoidIdeal K m := ⟨q, hIdealIsMaximal hq hqm⟩
  let ExpCastNonnegCondition : AlgebraMapCondition_5.submonoidIdeal K m := ⟨p, hIdealIsMaximal hp hpmImpl⟩
  have e₁ : (submoduleZMod_71 : AlgebraMapCondition_5.QuotientCarrier K L m) = (X₀ : AlgebraMapCondition_5.QuotientCarrier K L m) ^ (a * u) := by
    rw [← quotientIdentity_4]
    exact (quotientCarrierIff submoduleZMod_71 (X₀ ^ (a * u))).1 hLogHeightIdentity_5
  have e₂ : (ExpCastNonnegCondition : AlgebraMapCondition_5.QuotientCarrier K L m) = (submoduleZMod_71 : AlgebraMapCondition_5.QuotientCarrier K L m) ^ u' := by
    rw [← quotientIdentity_4]
    exact (quotientCarrierIff ExpCastNonnegCondition (submoduleZMod_71 ^ u')).1 hRelNonnegIdentity
  have hFinrankEqBy_39 : a * (u * u') ≡ a [MOD Module.finrank K L] := by
    rw [← hgen, ← pow_eq_pow_iff_modEq, pow_mul, key]
  have e₃ : (X₀ : AlgebraMapCondition_5.QuotientCarrier K L m) ^ (a * (u * u')) = (X₀ : AlgebraMapCondition_5.QuotientCarrier K L m) ^ a :=
    powIdentity_492 hn (powEqOne_65 m hcard hn _) hFinrankEqBy_39
  have e₄ : (ExpCastNonnegCondition : AlgebraMapCondition_5.QuotientCarrier K L m) =
      ((X₀ ^ a : AlgebraMapCondition_5.submonoidIdeal K m) : AlgebraMapCondition_5.QuotientCarrier K L m) := by
    rw [quotientIdentity_4, e₂, e₁, ← pow_mul, mul_assoc, e₃]
  exact (quotientCarrierIff ExpCastNonnegCondition (X₀ ^ a)).2 e₄

end

end ArtinReciprocity

end DeductionImpl
