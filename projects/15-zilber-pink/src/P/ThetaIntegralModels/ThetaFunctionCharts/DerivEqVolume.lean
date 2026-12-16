module
public import P.ThetaIntegralModels.ThetaFunctionCharts.InjectiveInjectiveAlgebraMapMinor
public import P.ThetaIntegralModels.ThetaConstants.EvenCondition
public import P.ThetaIntegralModels.ThetaFunctionCharts.ToSubmoduleIffAlgebraMap

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.CharZeroOpensCondition

private theorem algebraMapIdentity_289 (F : subalgebraOpens g) :
    subalgebraOpens_7 g F = algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_12 g F) := rfl

theorem valueEqZero_395 (j : Fin g) (x : FractionRing (subalgebraOpens g)) :
    derivationInProof_9 j (fractionRingSubalgebraOpens g x) = 0 := by
  have hb : ∀ F : subalgebraOpens g,
      derivationInProof_9 j (fractionRingSubalgebraOpens g (algebraMap (subalgebraOpens g) (FractionRing (subalgebraOpens g)) F)) = 0 := by
    intro F
    rw [fractionRingSubalgebraOpens, IsFractionRing.lift_algebraMap]
    change derivationInProof_9 j (subalgebraOpens_7 g F) = 0
    rw [algebraMapIdentity_289, algebraMapIdentity_59, subalgebraOpensEqZero_2, map_zero]
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := subalgebraOpens g) x
  rw [map_div₀, Derivation.leibniz_div, hb, hb]
  simp

private theorem powEqExp {M : ℕ} (hM : 0 < M) : expInProof_7 M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [expInProof_7, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem InjectiveInjectiveAlgebraMapMinor.algebraMapIdentity_19 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)] (hM : 0 < M)
    (T : InjectiveInjectiveAlgebraMapMinor g M c B) {x : ℂ} (hx : x ∈ subalgebraInProof_60 M) :
    ∃ b : B, algebraMap B (SubalgebraOpensCarrier g) b = algebraMap ℂ (SubalgebraOpensCarrier g) x := by
  rw [subalgebraInProof_60] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨T.root ^ (8 * M), by rw [map_pow, T.hAlgebraMapIdentity_3, ← map_pow, powEqExp hM]⟩
  | algebraMap n => exact ⟨n, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro hx hy
    exact ⟨b + b', by rw [(algebraMap B (SubalgebraOpensCarrier g)).map_add, (algebraMap ℂ (SubalgebraOpensCarrier g)).map_add, hb, hb']⟩
  | mul x y _ _ hx hy =>
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro hx hy
    exact ⟨b * b', by rw [(algebraMap B (SubalgebraOpensCarrier g)).map_mul, (algebraMap ℂ (SubalgebraOpensCarrier g)).map_mul, hb, hb']⟩

private abbrev arithmeticAbelianHeights_3 (g M : ℕ) :=
  CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M

private theorem vMemS_4 {B V : Type} [CommRing B] [AddCommGroup V] [Module B V] {S : Submodule B V}
    {v : V} {s : Set B} (hs : Ideal.span s = ⊤) (h : ∀ β ∈ s, β • v ∈ S) : v ∈ S := by
  have hle : Ideal.span s ≤ S.comap (LinearMap.toSpanSingleton B V v) :=
    Ideal.span_le.2 fun β hβ => by simpa using h β hβ
  rw [hs] at hle
  simpa using hle (Submodule.mem_top : (1 : B) ∈ ⊤)

private theorem existsLeOfDvdH1 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b c : CharZeroDerivationRankGermData g M) :
    ∃ s : CharZeroDerivationRankGermData g M, ∀ d, ArithmeticAbelianHeightsCondition_16 d s → EvenCondition a b c d := by
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  refine ⟨(fun j => ⟨((a.1 j : ℕ) + b.1 j + c.1 j) % 2, by omega⟩,
    fun j => ⟨((a.2 j : ℕ) + b.2 j + c.2 j) % 2, by omega⟩), fun d hd j => ?_⟩
  have h1 : (d.1 j : ℕ) % 2 = ((a.1 j : ℕ) + b.1 j + c.1 j) % 2 % 2 := (hd j).1
  have h1Impl : (d.2 j : ℕ) % 2 = ((a.2 j : ℕ) + b.2 j + c.2 j) % 2 % 2 := (hd j).2
  constructor <;> rw [Nat.even_iff] <;> omega

private theorem InjectiveInjectiveAlgebraMapMinor.vMemS_3 {M c₀ : ℕ} {B V : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]
    [AddCommGroup V] [Module B V] (hM : 0 < M) (h2 : 2 ∣ M) (T : InjectiveInjectiveAlgebraMapMinor g M c₀ B) {S : Submodule B V}
    {v : V} (a b : CharZeroDerivationRankGermData g M) (n : ℕ)
    (h : ∀ c d, EvenCondition a b c d → ((2 : B) ^ n * T.null c * T.null d) • v ∈ S) : v ∈ S := by
  refine vMemS_4 (T.hIdealEqTop_2 a) ?_
  rintro _ ⟨c, -, rfl⟩
  obtain ⟨s, hs⟩ := existsLeOfDvdH1 hM h2 a b c
  refine vMemS_4 (T.hIdealEqTop_2 s) ?_
  rintro _ ⟨d, hd, rfl⟩
  rw [smul_smul, ← Submodule.smul_mem_iff_of_isUnit S (T.isUnitInProof_5.pow n), smul_smul]
  convert h c d (hs d hd) using 2
  ring

private theorem InjectiveInjectiveAlgebraMapMinor.algebraMapIdentity_59 {M c : ℕ} {B : Type} [CommRing B]
    [Algebra B (SubalgebraOpensCarrier g)] (T : InjectiveInjectiveAlgebraMapMinor g M c B) (j : Fin g) (b : B) :
    derivationInProof_9 j (algebraMap B (SubalgebraOpensCarrier g) b) = 0 := by
  obtain ⟨x, hx⟩ := RingHom.mem_range.1 (T.mem_range b)
  rw [← hx, valueEqZero_395]

private def InjectiveInjectiveAlgebraMapMinor.derivationAdicCompletion {M c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]
    (T : InjectiveInjectiveAlgebraMapMinor g M c B) (j : Fin g) : Derivation B (SubalgebraOpensCarrier g) (SubalgebraOpensCarrier g) :=
  Derivation.mk'
    { toFun := derivationInProof_9 j
      map_add' := (derivationInProof_9 j).map_add
      map_smul' := fun b f => by
        simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, T.algebraMapIdentity_59,
          mul_zero, add_zero, Algebra.algebraMap_self_apply] }
    fun f f' => (derivationInProof_9 j).leibniz f f'

private theorem InjectiveInjectiveAlgebraMapMinor.fderivIdentity_9 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]
    (T : InjectiveInjectiveAlgebraMapMinor g M c B) (j : Fin g) (f : SubalgebraOpensCarrier g) : T.derivationAdicCompletion j f = derivationInProof_9 j f := rfl

private theorem algebraMapIdentity_211 (M : ℕ) (j : Fin g) (a : CharZeroDerivationRankGermData g M) :
    derivationInProof_9 j (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_2 M a)) =
      algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_21 g * subalgebraOpens_20 {j} M 1 a) := by
  rw [algebraMapIdentity_59, subalgebraOpens_2, Derivation.leibniz,
    subalgebraOpensEqZero, subalgebraOpensIdentity, smul_zero, add_zero, smul_eq_mul, Multiset.cons_zero]

private def algebraMapInProof_101 (M : ℕ) (b : CharZeroDerivationRankGermData g M) : SubalgebraOpensCarrier g :=
  algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_21 g ^ 4 * subalgebraOpens_20 0 M 2 b)

private theorem fIdentity_32 {f f' : subalgebraOpens_11 g} (h : ∀ x, subalgebraInProof_12.valueImpl x f = subalgebraInProof_12.valueImpl x f') :
    f = f' := Subtype.ext (funext h)

private theorem valueEqInl_3 (x : opensInProof_3 g) (s : Multiset (Fin g)) (M : ℕ) (r : ℂ)
    (c : CharZeroDerivationRankGermData g M) : subalgebraInProof_12.valueImpl x (subalgebraOpens_20 s M r c) =
      prodCexp s M (matrixInProof_68 fun t => x.1 (.inl t)) (r • fun j => x.1 (.inr (some j))) c := rfl

private theorem valueEqInr (x : opensInProof_3 g) : subalgebraInProof_12.valueImpl x (subalgebraOpens_21 g) = x.1 (.inr none) := rfl

private theorem valueEqInl_2 (x : opensInProof_3 g) :
    subalgebraInProof_12.valueImpl x (subalgebraOpens_12 g (subalgebraOpens_8 g)) = x.1 (.inl none) := rfl

private theorem valueEqInl (x : opensInProof_3 g) (s : Multiset (Fin g)) (M : ℕ)
    (c : CharZeroDerivationRankGermData g M) : subalgebraInProof_12.valueImpl x (subalgebraOpens_12 g (subalgebraOpens_9 s M c)) =
      prodCexp s M (matrixInProof_68 fun t => x.1 (.inl t)) 0 c := rfl

private theorem powEqAlgebraMap_7 {M : ℕ} {a b c d : CharZeroDerivationRankGermData g M} (l : arithmeticAbelianHeights_3 g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ g * prodCexp 0 M τ 0 c * prodCexp 0 M τ 0 d *
          (prodCexp 0 M τ z b * prodCexp {j} M τ z a - prodCexp 0 M τ z a * prodCexp {j} M τ z b) =
        ∑ x : arithmeticAbelianHeights_3 g M, l x * prodCexp 0 M τ z x.1 * prodCexp 0 M τ z x.2.1 *
          prodCexp 0 M τ 0 x.2.2.1 * prodCexp {j} M τ 0 x.2.2.2) (j : Fin g) :
    (2 : SubalgebraOpensCarrier g) ^ g * subalgebraOpens_7 g (expInProof_5 M c) * subalgebraOpens_7 g (expInProof_5 M d) *
        (algebraMapSubalgebraOpens M b * derivationInProof_9 j (algebraMapSubalgebraOpens M a) -
          algebraMapSubalgebraOpens M a * derivationInProof_9 j (algebraMapSubalgebraOpens M b)) =
      ∑ x : arithmeticAbelianHeights_3 g M, algebraMap ℂ (SubalgebraOpensCarrier g) (l x) * algebraMapSubalgebraOpens M x.1 * algebraMapSubalgebraOpens M x.2.1 *
        subalgebraOpens_7 g (expInProof_5 M x.2.2.1) * subalgebraOpens_13 M x.2.2.2 j := by
  have hA :
      (2 : subalgebraOpens_11 g) ^ g * subalgebraOpens_12 g (expInProof_5 M c) * subalgebraOpens_12 g (expInProof_5 M d) *
          (subalgebraOpens_2 M b * (subalgebraOpens_21 g * subalgebraOpens_20 {j} M 1 a) -
            subalgebraOpens_2 M a * (subalgebraOpens_21 g * subalgebraOpens_20 {j} M 1 b)) =
        ∑ x : arithmeticAbelianHeights_3 g M, algebraMap ℂ (subalgebraOpens_11 g) (l x) * subalgebraOpens_2 M x.1 * subalgebraOpens_2 M x.2.1 *
          subalgebraOpens_12 g (expInProof_5 M x.2.2.1) * subalgebraOpens_12 g (subalgebraOpens_8 g * subalgebraOpens_9 {j} M x.2.2.2) := by
    refine fIdentity_32 fun x => ?_
    have h := congrArg (fun t => x.1 (.inr none) ^ 2 * x.1 (.inl none) ^ 2 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      subalgebraOpens_2, expInProof_5, valueEqInl_3, valueEqInr, valueEqInl_2,
      valueEqInl, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (subalgebraOpens_11 g) (SubalgebraOpensCarrier g)] at h
  simp only [algebraMapSubalgebraOpens, algebraMapIdentity_211, subalgebraOpens_13, algebraMapIdentity_289, map_mul]
  linear_combination h

private theorem algebraMapIdentity_518 {M : ℕ} {e b c d : CharZeroDerivationRankGermData g M} (l : arithmeticAbelianHeights_3 g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ (g + 1) * prodCexp {j} M τ 0 e * prodCexp 0 M τ ((2 : ℂ) • z) b *
          prodCexp 0 M τ 0 c * prodCexp 0 M τ 0 d =
        ∑ x : arithmeticAbelianHeights_3 g M, l x * prodCexp 0 M τ z x.1 * prodCexp 0 M τ z x.2.1 *
          (prodCexp 0 M τ z x.2.2.2 * prodCexp {j} M τ z x.2.2.1 -
            prodCexp 0 M τ z x.2.2.1 * prodCexp {j} M τ z x.2.2.2)) (j : Fin g) :
    (2 : SubalgebraOpensCarrier g) ^ (g + 1) * subalgebraOpens_13 M e j * algebraMapInProof_101 M b * subalgebraOpens_7 g (expInProof_5 M c) *
        subalgebraOpens_7 g (expInProof_5 M d) =
      subalgebraOpens_7 g (subalgebraOpens_8 g) ^ 3 * ∑ x : arithmeticAbelianHeights_3 g M, algebraMap ℂ (SubalgebraOpensCarrier g) (l x) *
        algebraMapSubalgebraOpens M x.1 * algebraMapSubalgebraOpens M x.2.1 *
        (algebraMapSubalgebraOpens M x.2.2.2 * derivationInProof_9 j (algebraMapSubalgebraOpens M x.2.2.1) -
          algebraMapSubalgebraOpens M x.2.2.1 * derivationInProof_9 j (algebraMapSubalgebraOpens M x.2.2.2)) := by
  have hA :
      (2 : subalgebraOpens_11 g) ^ (g + 1) * subalgebraOpens_12 g (subalgebraOpens_8 g * subalgebraOpens_9 {j} M e) *
          (subalgebraOpens_21 g ^ 4 * subalgebraOpens_20 0 M 2 b) * subalgebraOpens_12 g (expInProof_5 M c) *
          subalgebraOpens_12 g (expInProof_5 M d) =
        subalgebraOpens_12 g (subalgebraOpens_8 g) ^ 3 * ∑ x : arithmeticAbelianHeights_3 g M, algebraMap ℂ (subalgebraOpens_11 g) (l x) *
          subalgebraOpens_2 M x.1 * subalgebraOpens_2 M x.2.1 *
          (subalgebraOpens_2 M x.2.2.2 * (subalgebraOpens_21 g * subalgebraOpens_20 {j} M 1 x.2.2.1) -
            subalgebraOpens_2 M x.2.2.1 * (subalgebraOpens_21 g * subalgebraOpens_20 {j} M 1 x.2.2.2)) := by
    refine fIdentity_32 fun x => ?_
    have h := congrArg (fun t => x.1 (.inl none) ^ 3 * x.1 (.inr none) ^ 4 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      subalgebraOpens_2, expInProof_5, valueEqInl_3, valueEqInr, valueEqInl_2,
      valueEqInl, one_smul, Finset.mul_sum]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (subalgebraOpens_11 g) (SubalgebraOpensCarrier g)] at h
  simp only [algebraMapSubalgebraOpens, algebraMapIdentity_211, subalgebraOpens_13, algebraMapInProof_101, algebraMapIdentity_289,
    map_mul, map_pow]
  linear_combination h

private theorem powEqAlgebraMap_5 {M : ℕ} {c : CharZeroDerivationRankGermData g M} (l : arithmeticAbelianHeights_3 g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ z : Fin g → ℂ,
      (2 : ℂ) ^ g * prodCexp 0 M τ z c ^ 4 =
        ∑ x : arithmeticAbelianHeights_3 g M, l x * prodCexp 0 M τ ((2 : ℂ) • z) x.1 * prodCexp 0 M τ 0 x.2.1 *
          prodCexp 0 M τ 0 x.2.2.1 * prodCexp 0 M τ 0 x.2.2.2) :
    subalgebraOpens_7 g (subalgebraOpens_8 g) ^ 3 * ((2 : SubalgebraOpensCarrier g) ^ g * algebraMapSubalgebraOpens M c ^ 4) =
      ∑ x : arithmeticAbelianHeights_3 g M, algebraMap ℂ (SubalgebraOpensCarrier g) (l x) * algebraMapInProof_101 M x.1 * subalgebraOpens_7 g (expInProof_5 M x.2.1) *
        subalgebraOpens_7 g (expInProof_5 M x.2.2.1) * subalgebraOpens_7 g (expInProof_5 M x.2.2.2) := by
  have hA :
      subalgebraOpens_12 g (subalgebraOpens_8 g) ^ 3 * ((2 : subalgebraOpens_11 g) ^ g * subalgebraOpens_2 M c ^ 4) =
        ∑ x : arithmeticAbelianHeights_3 g M, algebraMap ℂ (subalgebraOpens_11 g) (l x) * (subalgebraOpens_21 g ^ 4 * subalgebraOpens_20 0 M 2 x.1) *
          subalgebraOpens_12 g (expInProof_5 M x.2.1) * subalgebraOpens_12 g (expInProof_5 M x.2.2.1) *
          subalgebraOpens_12 g (expInProof_5 M x.2.2.2) := by
    refine fIdentity_32 fun x => ?_
    have h := congrArg (fun t => x.1 (.inl none) ^ 3 * x.1 (.inr none) ^ 4 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))))
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      subalgebraOpens_2, expInProof_5, valueEqInl_3, valueEqInr, valueEqInl_2,
      valueEqInl, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g)) hA
  simp only [map_mul, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (subalgebraOpens_11 g) (SubalgebraOpensCarrier g)] at h
  simp only [algebraMapSubalgebraOpens, algebraMapInProof_101, algebraMapIdentity_289, map_mul, map_pow]
  linear_combination h

private theorem valueNeZero_595 : subalgebraOpens_7 g (subalgebraOpens_8 g) ≠ 0 := fun h => by
  obtain ⟨t, ht⟩ := siegelMatrix (g := g)
  exact one_ne_zero (congrArg (fun f : subalgebraOpens g => f.1 ⟨fun o => o.elim 1 t, ht⟩)
    (injectiveSubalgebraOpens (h.trans (subalgebraOpens_7 g).map_zero.symm)) : (1 : ℂ) = 0)

private theorem InjectiveInjectiveAlgebraMapMinor.iteratedPreimageMembership_5 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)] (hM : 0 < M)
    (h2 : 2 ∣ M) (T : InjectiveInjectiveAlgebraMapMinor g M c B) (a b : CharZeroDerivationRankGermData g M) :
    (fun j : Fin g => algebraMapSubalgebraOpens M b * T.derivationAdicCompletion j (algebraMapSubalgebraOpens M a) -
      algebraMapSubalgebraOpens M a * T.derivationAdicCompletion j (algebraMapSubalgebraOpens M b)) ∈
        Submodule.span B {v : Fin g → SubalgebraOpensCarrier g | ∃ w ∈ iteratedPreimage B (algebraMapSubalgebraOpens (g := g) M) 2, ∃ e,
          v = w • subalgebraOpens_13 M e} := by
  refine T.vMemS_3 hM h2 a b g fun c₁ d hcd => ?_
  obtain ⟨l, hl, hrel⟩ := powEqSum_5 hM h2 hcd
  choose β hβ using fun x => T.algebraMapIdentity_19 hM (hl x)
  have key : ((2 : B) ^ g * T.null c₁ * T.null d) • (fun j => algebraMapSubalgebraOpens M b *
      T.derivationAdicCompletion j (algebraMapSubalgebraOpens M a) - algebraMapSubalgebraOpens M a * T.derivationAdicCompletion j (algebraMapSubalgebraOpens M b)) =
      ∑ x : arithmeticAbelianHeights_3 g M, (β x * T.null x.2.2.1) •
        ((algebraMapSubalgebraOpens M x.1 * algebraMapSubalgebraOpens M x.2.1) • subalgebraOpens_13 M x.2.2.2) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.hAlgebraMapEqSubalgebraOpens, hβ, InjectiveInjectiveAlgebraMapMinor.fderivIdentity_9]
    exact (powEqAlgebraMap_7 l hrel j).trans (Finset.sum_congr rfl fun x _ => by ring)
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, mulMemIteratedPreimage_2 (iteratedPreimageMembership_2 _ x.1) (iteratedPreimageMembership_2 _ x.2.1), x.2.2.2, rfl⟩)

private theorem InjectiveInjectiveAlgebraMapMinor.iteratedPreimageMembership_8 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]
    (hM : 0 < M) (h2 : 2 ∣ M) (T : InjectiveInjectiveAlgebraMapMinor g M c B) (b e : CharZeroDerivationRankGermData g M) :
    (algebraMapInProof_101 M b / subalgebraOpens_7 g (subalgebraOpens_8 g) ^ 3) • subalgebraOpens_13 M e ∈
      Submodule.span B {v : Fin g → SubalgebraOpensCarrier g | ∃ w ∈ iteratedPreimage B (algebraMapSubalgebraOpens (g := g) M) 2, ∃ a b,
        v = w • fun j : Fin g =>
        algebraMapSubalgebraOpens M b * T.derivationAdicCompletion j (algebraMapSubalgebraOpens M a) -
          algebraMapSubalgebraOpens M a * T.derivationAdicCompletion j (algebraMapSubalgebraOpens M b)} := by
  refine T.vMemS_3 hM h2 e b (g + 1) fun c₁ d hcd => ?_
  obtain ⟨l, hl, hrel⟩ := powEqSum_9 hM h2 hcd
  choose β hβ using fun x => T.algebraMapIdentity_19 hM (hl x)
  have hκ := pow_ne_zero 3 (valueNeZero_595 (g := g))
  have key : ((2 : B) ^ (g + 1) * T.null c₁ * T.null d) •
      ((algebraMapInProof_101 M b / subalgebraOpens_7 g (subalgebraOpens_8 g) ^ 3) • subalgebraOpens_13 M e) =
      ∑ x : arithmeticAbelianHeights_3 g M, β x • ((algebraMapSubalgebraOpens M x.1 * algebraMapSubalgebraOpens M x.2.1) • fun j =>
        algebraMapSubalgebraOpens M x.2.2.2 * T.derivationAdicCompletion j (algebraMapSubalgebraOpens M x.2.2.1) -
          algebraMapSubalgebraOpens M x.2.2.1 * T.derivationAdicCompletion j (algebraMapSubalgebraOpens M x.2.2.2)) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.hAlgebraMapEqSubalgebraOpens, hβ, InjectiveInjectiveAlgebraMapMinor.fderivIdentity_9]
    calc _ = (2 : SubalgebraOpensCarrier g) ^ (g + 1) * subalgebraOpens_13 M e j * algebraMapInProof_101 M b *
          subalgebraOpens_7 g (expInProof_5 M c₁) * subalgebraOpens_7 g (expInProof_5 M d) / subalgebraOpens_7 g (subalgebraOpens_8 g) ^ 3 := by
          ring
      _ = subalgebraOpens_7 g (subalgebraOpens_8 g) ^ 3 * (∑ x : arithmeticAbelianHeights_3 g M, algebraMap ℂ (SubalgebraOpensCarrier g) (l x) *
          algebraMapSubalgebraOpens M x.1 * algebraMapSubalgebraOpens M x.2.1 *
          (algebraMapSubalgebraOpens M x.2.2.2 * derivationInProof_9 j (algebraMapSubalgebraOpens M x.2.2.1) -
            algebraMapSubalgebraOpens M x.2.2.1 * derivationInProof_9 j (algebraMapSubalgebraOpens M x.2.2.2))) /
            subalgebraOpens_7 g (subalgebraOpens_8 g) ^ 3 := by rw [algebraMapIdentity_518 l hrel j]
      _ = _ := by
          rw [mul_div_cancel_left₀ _ hκ]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, mulMemIteratedPreimage_2 (iteratedPreimageMembership_2 _ x.1) (iteratedPreimageMembership_2 _ x.2.1), x.2.2.1, x.2.2.2, rfl⟩)

private theorem InjectiveInjectiveAlgebraMapMinor.iteratedPreimageMembership_3 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]
    (hM : 0 < M) (h2 : 2 ∣ M) (T : InjectiveInjectiveAlgebraMapMinor g M c B) (c₁ e : CharZeroDerivationRankGermData g M) :
    algebraMapSubalgebraOpens M c₁ ^ 4 • subalgebraOpens_13 M e ∈
      Submodule.span B {v : Fin g → SubalgebraOpensCarrier g | ∃ w ∈ iteratedPreimage B (algebraMapSubalgebraOpens (g := g) M) 2, ∃ a b,
        v = w • fun j : Fin g =>
        algebraMapSubalgebraOpens M b * T.derivationAdicCompletion j (algebraMapSubalgebraOpens M a) -
          algebraMapSubalgebraOpens M a * T.derivationAdicCompletion j (algebraMapSubalgebraOpens M b)} := by
  obtain ⟨l, hl, hrel⟩ := powEqSum_4 hM h2 c₁
  choose β hβ using fun x => T.algebraMapIdentity_19 hM (hl x)
  have hκ := pow_ne_zero 3 (valueNeZero_595 (g := g))
  rw [← Submodule.smul_mem_iff_of_isUnit _ (T.isUnitInProof_5.pow g)]
  have key : (2 : B) ^ g • (algebraMapSubalgebraOpens M c₁ ^ 4 • subalgebraOpens_13 M e) =
      ∑ x : arithmeticAbelianHeights_3 g M, (β x * T.null x.2.1 * T.null x.2.2.1 * T.null x.2.2.2) •
        ((algebraMapInProof_101 M x.1 / subalgebraOpens_7 g (subalgebraOpens_8 g) ^ 3) • subalgebraOpens_13 M e) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.hAlgebraMapEqSubalgebraOpens, hβ]
    calc _ = subalgebraOpens_7 g (subalgebraOpens_8 g) ^ 3 * ((2 : SubalgebraOpensCarrier g) ^ g * algebraMapSubalgebraOpens M c₁ ^ 4) /
          subalgebraOpens_7 g (subalgebraOpens_8 g) ^ 3 * subalgebraOpens_13 M e j := by
          rw [mul_div_cancel_left₀ _ hκ]
          ring
      _ = _ := by
          rw [powEqAlgebraMap_5 l hrel, Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (T.iteratedPreimageMembership_8 hM h2 x.1 e)

private theorem InjectiveInjectiveAlgebraMapMinor.algebraMapEqMatrix_3 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]
    (T : InjectiveInjectiveAlgebraMapMinor g M c B) (E : Fin g → CharZeroDerivationRankGermData g M) :
    algebraMap B (SubalgebraOpensCarrier g) (T.minor E) =
      subalgebraOpens_14 g c * (Matrix.of fun i j => subalgebraOpens_13 M (E i) j).det := by
  have hm : (Matrix.of fun i j => subalgebraOpens_13 M (E i) j) =
      (subalgebraOpens_7 g).mapMatrix (subalgebraOpens_8 g • Matrix.of fun i j => subalgebraOpens_9 {j} M (E i)) := by
    ext i j
    rfl
  rw [T.hAlgebraMapEqVolume, subalgebraOpens_14, subalgebraOpens_4, hm, ← AlgHom.map_det, det_smul, Fintype.card_fin, mul_assoc,
    ← map_mul]
  congr 2
  ring

theorem InjectiveInjectiveAlgebraMapMinor.derivEqVolume {M c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : InjectiveInjectiveAlgebraMapMinor g M c B) : ∃ P : DerivDerivationVolumeMinorData B (CharZeroDerivationRankGermData g M) g (algebraMapSubalgebraOpens M),
      (∀ j f, P.deriv j f = derivationInProof_9 j f) ∧ P.carrierInProof_2 = subalgebraOpens_13 M ∧
        P.volume = subalgebraOpens_14 g c ∧ P.minor = T.minor :=
  ⟨{ deriv := T.derivationAdicCompletion
     carrierInProof_2 := subalgebraOpens_13 M
     volume := subalgebraOpens_14 g c
     minor := T.minor
     hAlgebraMapEqVolume := T.algebraMapEqMatrix_3
     hIdealEqTop := T.hIdealEqTop
     wronskian := T.iteratedPreimageMembership_5 hM h2
     gradient := T.iteratedPreimageMembership_3 hM h2 }, fun _ _ => rfl, rfl, rfl, rfl⟩

end Arithmetic.AbelianHeights
