import P.SiegelThetaBounds.ThetaCharacteristics.IsLeftIsTranscendenceBasis
import P.SiegelThetaBounds.ThetaCharacteristics.Clear
import P.SiegelThetaBounds.ThetaCharacteristics.IsForm

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.PbImpl
open SiegelModularVarieties.IntegralClosureBounds MvPolynomial Filter Topology

variable {σ L : Type} [Field L] [CharZero L] {T : σ → L}

def mvPolynomialInProof_87 (T : σ → L) : MvPolynomial σ ℚ →+* L := (aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom

@[simp] theorem mvPolynomialIdentity_55 (i : σ) : mvPolynomialInProof_87 T (X i) = T i := by simp [mvPolynomialInProof_87]

@[simp] theorem mvPolynomialEqQ_2 (q : ℚ) : mvPolynomialInProof_87 T (C q) = q := by simp [mvPolynomialInProof_87]

theorem mvPolynomialMemA {S : Type} [SetLike S L] [SubringClass S L] (A : S) (h1 : ∀ i, T i ∈ A) (h2 : ∀ q : ℚ, (q : L) ∈ A)
    (f : MvPolynomial σ ℚ) : mvPolynomialInProof_87 T f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C q => rw [mvPolynomialEqQ_2]; exact h2 q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, mvPolynomialIdentity_55]; exact mul_mem hp (h1 i)

theorem mvPolynomialIff_7 {a : L} : a ∈ subringInProof_12 T ↔ (mvPolynomialInProof_87 T).IsIntegralElem a := by
  rw [aMemO_2, isIntegralIffPolynomial]
  exact forall_congr' fun O => ⟨fun h hx => h (fun i => by simpa using hx (X i)) fun q => by simpa using hx (C q),
    fun h h1 h2 => h (mvPolynomialMemA O h1 h2)⟩

theorem hom_ext_of_comp_eq {R : Type} [CommRing R] {f g : MvPolynomial σ ℚ →+* R} (h : ∀ i, f (X i) = g (X i)) : f = g :=
  ringHom_ext' (RingHom.ext_rat _ _) h

theorem isIntegralElemInProof_4 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {f : R →+* A} {i : A →+* B}
    (hi : Function.Injective i) {a : A} (h : (i.comp f).IsIntegralElem (i a)) : f.IsIntegralElem a := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp, hi (by rw [Polynomial.hom_eval₂, e, map_zero])⟩

theorem isIntegralElemInProof {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {f : R →+* A} (i : A →+* B)
    {a : A} (h : f.IsIntegralElem a) : (i.comp f).IsIntegralElem (i a) := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp, by rw [← Polynomial.hom_eval₂, e, map_zero]⟩

def mvPolynomialInProof_56 (T : σ → L) : MvPolynomial σ ℚ →+* subringInProof_12 T := (mvPolynomialInProof_87 T).codRestrict _ (mvPolynomialMemA _ (aMembershipSubringMembershipMem T) (subringMembership_4 T))

theorem mvPolynomialIsIntegral : (mvPolynomialInProof_56 T).IsIntegral := fun a =>
  isIntegralElemInProof_4 (i := (subringInProof_12 T).subtype) Subtype.val_injective (mvPolynomialIff_7.1 a.2)

theorem mvPolynomialIdentity_419 {F : Type} [Field F] [CharZero F] (φ : subringInProof_12 T →+* F) :
    φ.comp (mvPolynomialInProof_56 T) = mvPolynomialInProof_87 fun i => val φ (T i) :=
  hom_ext_of_comp_eq fun i => by
    rw [mvPolynomialIdentity_55, valInProof φ (aMembershipSubringMembershipMem T i)]
    exact congrArg φ (Subtype.ext (mvPolynomialIdentity_55 i))

theorem mvPolynomialIdentity_244 {F : Type} [Field F] [CharZero F] (φ : subringInProof_12 T →+* F) (f : MvPolynomial σ ℚ) :
    val φ (mvPolynomialInProof_87 T f) = mvPolynomialInProof_87 (fun i => val φ (T i)) f := by
  rw [← mvPolynomialIdentity_419]; exact valInProof φ (mvPolynomialInProof_56 T f).2

theorem evalEqZero_18 {F : Type} [Field F] [CharZero F] (φ : subringInProof_12 T →+* F) {a : L} (ha : a ∈ subringInProof_12 T)
    {p : Polynomial (MvPolynomial σ ℚ)} (h : p.eval₂ (mvPolynomialInProof_87 T) a = 0) :
    p.eval₂ (mvPolynomialInProof_87 fun i => val φ (T i)) (val φ a) = 0 := by
  have : p.eval₂ (mvPolynomialInProof_56 T) ⟨a, ha⟩ = 0 := Subtype.ext ((Polynomial.hom_eval₂ p (mvPolynomialInProof_56 T) (subringInProof_12 T).subtype _).trans h)
  rw [← mvPolynomialIdentity_419, valInProof φ ha, ← Polynomial.hom_eval₂, this, map_zero]

theorem aMembership_14 {a : L} (h : IsAlgebraic ℚ a) : a ∈ subringInProof_12 T := by
  obtain ⟨p, hp, e⟩ := h.isIntegral
  exact aMembership_12 (hp.map (algebraMap ℚ L)) (fun k => by rw [Polynomial.coeff_map]; exact subringMembership_4 T _)
    (by rwa [Polynomial.eval_map])

theorem injectiveInProof_94 {R B C : Type} [CommRing R] [Nontrivial R] [CommRing B] [IsDomain B] [CommRing C] {j : R →+* B}
    (hj : j.IsIntegral) (e : B →+* C) (h : Function.Injective (e.comp j)) : Function.Injective e := by
  letI := j.toAlgebra
  haveI : Algebra.IsIntegral R B := ⟨hj⟩
  rw [RingHom.injective_iff_ker_eq_bot] at h ⊢
  exact Ideal.eq_bot_of_comap_eq_bot (R := R) h

theorem intermediateFieldEqAlgebraMap {F : Type} [Field F] [CharZero F] (hT : IsTranscendenceBasis ℚ T) (φ : subringInProof_12 T →+* F)
    (hφ : AlgebraicIndependent ℚ fun i => val φ (T i)) : ∃ j : L →+* F, ∀ a ∈ subringInProof_12 T, j a = val φ a := by
  have hinj : Function.Injective φ := injectiveInProof_94 mvPolynomialIsIntegral φ (by rw [mvPolynomialIdentity_419]; exact hφ)
  have hle : ∀ x : Algebra.adjoin ℚ (Set.range T), (x : L) ∈ subringInProof_12 T := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨f, rfl⟩ := hx
    exact (mvPolynomialInProof_56 T f).2
  haveI : IsFractionRing (subringInProof_12 T) L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨y, hy, p, hp, e⟩ := (hT.isAlgebraic.1 z).exists_integral_multiple
    refine ⟨⟨y • z, aMembership_12 (hp.map (algebraMap _ L)) (fun k => by rw [Polynomial.coeff_map]; exact hle _)
      (by rwa [Polynomial.eval_map])⟩, ⟨y, hle y⟩, ?_⟩
    have hy' : (y : L) ≠ 0 := fun h => hy (Subtype.ext h)
    show z = (y : L) * z / y
    field_simp
  exact ⟨IsFractionRing.lift hinj, fun a ha => by
    rw [valInProof φ ha]; exact IsFractionRing.lift_algebraMap hinj ⟨a, ha⟩⟩

theorem existsIsIntegralElem {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (j : A →+* C)
    (hj : Function.Injective j) (e : B →+* C) (h : ∀ b, ∃ a, j a = e b) : ∃ ι : B →+* A, ∀ b, j (ι b) = e b := by
  choose f hf using h
  exact ⟨⟨⟨⟨f, hj (by simp [hf])⟩, fun a b => hj (by simp [hf])⟩, hj (by simp [hf]), fun a b => hj (by simp [hf])⟩, hf⟩

variable [IsAlgClosed L]

theorem xIdentity_104 {F : Type} [Field F] (j : L →+* F) {x : F} (h : (j.comp (mvPolynomialInProof_87 T)).IsIntegralElem x) :
    ∃ a ∈ subringInProof_12 T, j a = x := by
  obtain ⟨p, hp, e⟩ := id h
  obtain ⟨a, rfl⟩ := (IsAlgClosed.splits (p.map (mvPolynomialInProof_87 T))).mem_range_of_isRoot (hp.map _).ne_zero (i := j) (x := x)
    (by rwa [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map])
  exact ⟨a, mvPolynomialIff_7.2 (isIntegralElemInProof_4 j.injective h), rfl⟩

theorem algebraicNumbersIdentity_3 {F : Type} [Field F] (hT : IsTranscendenceBasis ℚ T) (j j' : L →+* F)
    (h : ∀ i, j' (T i) = j (T i)) : ∃ g : L ≃ₐ[submoduleMatrix_5 T] L, ∀ a, j (g a) = j' a := by
  haveI := hT.isAlgebraic_field
  have hK : j'.comp (algebraMap (submoduleMatrix_5 T) L) = j.comp (algebraMap (submoduleMatrix_5 T) L) := by
    ext ⟨b, hb⟩
    show j' b = j b
    induction hb using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | algebraMap q => exact DFunLike.congr_fun (RingHom.ext_rat (j'.comp (algebraMap ℚ L)) (j.comp (algebraMap ℚ L))) q
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  obtain ⟨ι, hι⟩ := existsIsIntegralElem j j.injective j' fun b => by
    obtain ⟨p, hp, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := submoduleMatrix_5 T) b).isIntegral
    exact (IsAlgClosed.splits (p.map (algebraMap (submoduleMatrix_5 T) L))).mem_range_of_isRoot (hp.map _).ne_zero
      (by rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, ← hK, ← Polynomial.hom_eval₂, e, map_zero])
  let ι' : L →ₐ[submoduleMatrix_5 T] L := { ι with commutes' := fun b => j.injective ((hι _).trans (DFunLike.congr_fun hK b)) }
  exact ⟨AlgEquiv.ofBijective ι' (Algebra.IsAlgebraic.algHom_bijective ι'), hι⟩

theorem isIntegralElemInProof_2 (hE : PtsMatrixCondition) {𝒜 : Type} [CommRing 𝒜] [IsDomain 𝒜] (hT : AlgebraicIndependent ℚ T)
    (mvPowerSeriesDegree : MvPolynomial σ ℚ →+* 𝒜) (e₀ : 𝒜 →+* ℂ) (j : L →+* ℂ) (hj : e₀.comp mvPowerSeriesDegree = j.comp (mvPolynomialInProof_87 T)) :
    (∀ b, mvPowerSeriesDegree.IsIntegralElem b → ∃ a ∈ subringInProof_12 T, j a = e₀ b) ∧ ∀ e : 𝒜 →+* ℂ, ∃ ψ : subringInProof_12 T →+* ℂ,
      ∀ b, mvPowerSeriesDegree.IsIntegralElem b → ∀ a, j a = e₀ b → val ψ a = e b := by
  have h1 : ∀ b, mvPowerSeriesDegree.IsIntegralElem b → ∃ a ∈ subringInProof_12 T, j a = e₀ b := fun b hb => xIdentity_104 j (hj ▸ isIntegralElemInProof e₀ hb)
  refine ⟨h1, fun e => ?_⟩
  letI := mvPowerSeriesDegree.toAlgebra
  let B := (integralClosure (MvPolynomial σ ℚ) 𝒜).toSubring
  let mvPolynomialCodRestrict : MvPolynomial σ ℚ →+* B := mvPowerSeriesDegree.codRestrict B fun f => mvPowerSeriesDegree.isIntegralElem_map
  have hB : mvPolynomialCodRestrict.IsIntegral := fun b => isIntegralElemInProof_4 (i := B.subtype) Subtype.val_injective b.2
  have hinj : Function.Injective (e₀.comp B.subtype) := injectiveInProof_94 hB _ (by
    show Function.Injective (e₀.comp mvPowerSeriesDegree)
    rw [hj]; exact j.injective.comp hT)
  have hji : Function.Injective (j.comp (subringInProof_12 T).subtype) := j.injective.comp Subtype.val_injective
  obtain ⟨ι, hι⟩ := existsIsIntegralElem _ hji (e₀.comp B.subtype) fun b =>
    let ⟨a, ha, e⟩ := h1 b b.2; ⟨⟨a, ha⟩, e⟩
  have hc : ι.comp mvPolynomialCodRestrict = mvPolynomialInProof_56 T := RingHom.ext fun f => hji ((hι _).trans (DFunLike.congr_fun hj f))
  obtain ⟨ψ, hψ⟩ := hE B (subringInProof_12 T) ℂ ι (e.comp B.subtype) (RingHom.IsIntegral.tower_top mvPolynomialCodRestrict ι (hc ▸ mvPolynomialIsIntegral)) fun b hb => by
    have : b = 0 := hinj (by rw [← hι, RingHom.mem_ker.1 hb, map_zero, map_zero])
    rw [this]; exact zero_mem _
  refine ⟨ψ, fun b hb a ha => ?_⟩
  have : a = ι ⟨b, hb⟩ := j.injective (ha.trans (hι ⟨b, hb⟩).symm)
  rw [this, valInProof ψ (ι ⟨b, hb⟩).2]
  exact DFunLike.congr_fun hψ ⟨b, hb⟩

theorem isIntegralElemInProof_6 {R 𝒜 ι κ : Type} [CommRing R] [CommRing 𝒜] [IsDomain 𝒜] [Fintype κ] (mvPowerSeriesDegree : R →+* 𝒜)
    (u : ι → 𝒜) (hf : (Set.range u).Finite)
    (h : ∀ a, ∃ (c : κ → 𝒜) (b : κ → ι), (∀ m, mvPowerSeriesDegree.IsIntegralElem (c m)) ∧ u a ^ 4 = ∑ m, c m * u (b m)) (a : ι) :
    mvPowerSeriesDegree.IsIntegralElem (u a) := by
  let i := algebraMap 𝒜 (FractionRing 𝒜)
  refine isIntegralElemInProof_4 (i := i) (IsFractionRing.injective _ _) ((isIntegralIffPolynomial _).2 fun O hO => ?_)
  obtain ⟨_, ⟨a₀, rfl⟩, hm⟩ := Set.exists_max_image _ (fun x => O.valuation (i x)) hf ⟨_, a, rfl⟩
  refine (O.valuation_le_one_iff _).1 ((hm _ ⟨a, rfl⟩).trans (not_lt.1 fun hlt => ?_))
  obtain ⟨c, b, hc, e⟩ := h a₀
  have h1 : O.valuation (i (u a₀)) ^ 4 ≤ O.valuation (i (u a₀)) ^ 1 := by
    rw [← map_pow, ← map_pow, e, map_sum, pow_one]
    refine O.valuation.map_sum_le fun m _ => ?_
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ((isIntegralIffPolynomial _).1 (isIntegralElemInProof i (hc m)) O hO))).trans
      (hm _ ⟨_, rfl⟩)
  exact absurd h1 (not_le.2 (pow_lt_pow_right₀ hlt (by norm_num)))

end SiegelModularVarieties.GaloisOrbitLemmas.PbImpl
