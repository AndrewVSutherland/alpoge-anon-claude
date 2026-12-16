module
public import P.ThetaIntegralModels.ThetaFunctionCharts.DerivEqVolume
public import P.ThetaNullHeights.SizedThetaPresentations.SubalgebraEqProdCexp

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.CharZeroOpensCondition

section Lift

variable {M : ℕ}

def derivationInProof_48 (t : arithmeticAbelianHeights_4 g) : Derivation ℂ (SubalgebraOpensCarrier g) (SubalgebraOpensCarrier g) :=
  (algebraMapIdentity_106 (nonZeroDivisors (subalgebraOpens_11 g)) (derivationSubalgebraOpens_2 t)).choose

@[simp]
theorem derivationEqAlgebraMap_9 (t : arithmeticAbelianHeights_4 g) (F : subalgebraOpens_11 g) :
    derivationInProof_48 t (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) F) =
      algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (derivationSubalgebraOpens_2 t F) :=
  (algebraMapIdentity_106 (nonZeroDivisors (subalgebraOpens_11 g)) (derivationSubalgebraOpens_2 t)).choose_spec F

theorem algebraMapIdentity_306 (F : subalgebraOpens g) :
    subalgebraOpens_7 g F = algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_12 g F) := rfl

theorem valueEqZero_547 (j : Fin g) (F : subalgebraOpens g) : derivationInProof_9 j (subalgebraOpens_7 g F) = 0 := by
  rw [algebraMapIdentity_306, algebraMapIdentity_59, subalgebraOpensEqZero_2, map_zero]

theorem derivationEqSubalgebra (t : arithmeticAbelianHeights_4 g) (F : subalgebraOpens g) :
    derivationInProof_48 t (subalgebraOpens_7 g F) =
      subalgebraOpens_7 g (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) F) := by
  rw [algebraMapIdentity_306, derivationEqAlgebraMap_9, subalgebraOpensIdentity_2]
  rfl

def subalgebraOpens_22 (g : ℕ) : SubalgebraOpensCarrier g := subalgebraOpens_7 g (subalgebraOpens_8 g)

def algebraMapInProof_28 (g : ℕ) : SubalgebraOpensCarrier g := algebraMap ℂ (SubalgebraOpensCarrier g) (2 * Real.pi * I)

def subalgebraOpens_29 (s : Multiset (Fin g)) (M : ℕ) (e : CharZeroDerivationRankGermData g M) : SubalgebraOpensCarrier g :=
  subalgebraOpens_7 g (subalgebraOpens_9 s M e)

theorem expEqSubalgebraOpens_2 (e : CharZeroDerivationRankGermData g M) :
    subalgebraOpens_7 g (expInProof_5 M e) = subalgebraOpens_22 g * subalgebraOpens_29 0 M e := by
  rw [expInProof_5, map_mul]
  rfl

theorem subalgebraOpensNeZero_2 : subalgebraOpens_22 g ≠ 0 := by
  refine (map_ne_zero_iff (subalgebraOpens_7 g) injectiveSubalgebraOpens).2 fun h => ?_
  obtain ⟨t, ht⟩ := siegelMatrix (g := g)
  obtain ⟨x, -, hx⟩ := matrixIdentity_48 (τ := matrixInProof_117 t) ht 1
  have h1 : subalgebraInProof_12.valueImpl x (subalgebraOpens_8 g) = 1 := hx
  rw [h, map_zero] at h1
  exact zero_ne_one h1

def subalgebraOpens_54 (s : Multiset (Fin g)) (M : ℕ) (e : CharZeroDerivationRankGermData g M) : subalgebraOpens_11 g :=
  subalgebraOpens_21 g * subalgebraOpens_20 s M 1 e

def algebraMapSubalgebraOpens_5 (s : Multiset (Fin g)) (M : ℕ) (e : CharZeroDerivationRankGermData g M) : SubalgebraOpensCarrier g :=
  algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (subalgebraOpens_54 s M e)

theorem arithmeticAbelianHeightsEq_2 (e : CharZeroDerivationRankGermData g M) : algebraMapSubalgebraOpens M e = algebraMapSubalgebraOpens_5 0 M e := rfl

theorem valueNeZero_185 (e : CharZeroDerivationRankGermData g M) : algebraMapSubalgebraOpens_5 0 M e ≠ 0 :=
  valueNeZero_47 M e

theorem subalgebraOpensDerivationEq (j : Fin g) (s : Multiset (Fin g)) (e : CharZeroDerivationRankGermData g M) :
    derivationInProof_9 j (algebraMapSubalgebraOpens_5 s M e) = algebraMapSubalgebraOpens_5 (j ::ₘ s) M e := by
  rw [algebraMapSubalgebraOpens_5, algebraMapIdentity_59, subalgebraOpens_54, Derivation.leibniz, subalgebraOpensEqZero,
    subalgebraOpensIdentity, smul_zero, add_zero, smul_eq_mul]
  rfl

theorem derivationEqZero_5 (s : Multiset (Fin g)) (e : CharZeroDerivationRankGermData g M) :
    derivationInProof_48 none (algebraMapSubalgebraOpens_5 s M e) = 0 := by
  rw [algebraMapSubalgebraOpens_5, derivationEqAlgebraMap_9, subalgebraOpens_54, Derivation.leibniz, subalgebraOpensEqZero_5,
    subalgebraOpensEqZero_4, smul_zero, smul_zero, add_zero, map_zero]

theorem derivationEqAlgebraMap_7 (p : arithmeticAbelianHeights g) (s : Multiset (Fin g)) (e : CharZeroDerivationRankGermData g M) :
    derivationInProof_48 (some p) (algebraMapSubalgebraOpens_5 s M e) = algebraMapInProof_28 g * algebraMapSubalgebraOpens_5 (p.1.1 ::ₘ p.1.2 ::ₘ s) M e := by
  have h : derivationSubalgebraOpens_2 (some p) (subalgebraOpens_54 s M e) =
      algebraMap ℂ (subalgebraOpens_11 g) (2 * Real.pi * I) * subalgebraOpens_54 (p.1.1 ::ₘ p.1.2 ::ₘ s) M e := by
    rw [subalgebraOpens_54, subalgebraOpens_54, Derivation.leibniz, subalgebraOpensEqZero_5,
      subalgebraOpensIdentity_5, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
    ring
  rw [algebraMapSubalgebraOpens_5, derivationEqAlgebraMap_9, h, map_mul, ← IsScalarTower.algebraMap_apply]
  rfl

private theorem fEqG_25 {ι : Type} [Fintype ι] {U : TopologicalSpace.Opens (ι → ℂ)} {F G : subalgebraInProof_12 U}
    (h : ∀ x, subalgebraInProof_12.valueImpl x F = subalgebraInProof_12.valueImpl x G) : F = G :=
  Subtype.ext (funext h)

private theorem subalgebraEqInr (s : Multiset (Fin g)) (e : CharZeroDerivationRankGermData g M) (x : opensInProof_3 g) :
    subalgebraInProof_12.valueImpl x (subalgebraOpens_54 s M e) = x.1 (.inr none) *
      prodCexp s M (matrixInProof_68 fun t => x.1 (.inl t)) ((1 : ℂ) • fun j => x.1 (.inr (some j))) e := rfl

private theorem valueEqInl (s : Multiset (Fin g)) (e : CharZeroDerivationRankGermData g M) (x : opensInProof_3 g) :
    subalgebraInProof_12.valueImpl x (subalgebraOpens_12 g (subalgebraOpens_9 s M e)) =
      prodCexp s M (matrixInProof_68 fun t => x.1 (.inl t)) 0 e := by
  rw [← subalgebraOpensIdentity_4]
  show prodCexp s M _ ((0 : ℂ) • fun j => x.1 (.inr (some j))) e = _
  rw [zero_smul]

private theorem subalgebraEqMatrix_4 (s : Multiset (Fin g)) (e : CharZeroDerivationRankGermData g M) (x : opensInProof g) :
    subalgebraInProof_12.valueImpl x (subalgebraOpens_9 s M e) = prodCexp s M (matrixInProof_68 x.1) 0 e := rfl

abbrev arithmeticAbelianHeights_277 (g M : ℕ) := CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M

def arithmeticAbelianHeights_174 (j k : Fin g) (a b : CharZeroDerivationRankGermData g M) : SubalgebraOpensCarrier g :=
  algebraMapSubalgebraOpens_5 {j, k} M a * algebraMapSubalgebraOpens_5 0 M b + algebraMapSubalgebraOpens_5 0 M a * algebraMapSubalgebraOpens_5 {j, k} M b -
    algebraMapSubalgebraOpens_5 {j} M a * algebraMapSubalgebraOpens_5 {k} M b - algebraMapSubalgebraOpens_5 {k} M a * algebraMapSubalgebraOpens_5 {j} M b

theorem subalgebraEqAlgebraMap (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : CharZeroDerivationRankGermData g M}
    (h : EvenCondition a b c d) :
    ∃ l : arithmeticAbelianHeights_277 g M → ℂ, (∀ x, l x ∈ subalgebraInProof_60 M) ∧
      (2 : SubalgebraOpensCarrier g) ^ g * subalgebraOpens_29 0 M c * subalgebraOpens_29 0 M d * (algebraMapSubalgebraOpens_5 0 M a * algebraMapSubalgebraOpens_5 0 M b) =
        ∑ x, algebraMap ℂ (SubalgebraOpensCarrier g) (l x) * algebraMapSubalgebraOpens_5 0 M x.1 * algebraMapSubalgebraOpens_5 0 M x.2.1 *
          (subalgebraOpens_29 0 M x.2.2.1 * subalgebraOpens_29 0 M x.2.2.2) ∧
      ∀ j k : Fin g, (2 : SubalgebraOpensCarrier g) ^ g * subalgebraOpens_29 0 M c * subalgebraOpens_29 0 M d * arithmeticAbelianHeights_174 j k a b =
        ∑ x, algebraMap ℂ (SubalgebraOpensCarrier g) (l x) * algebraMapSubalgebraOpens_5 0 M x.1 * algebraMapSubalgebraOpens_5 0 M x.2.1 *
          (subalgebraOpens_29 {j, k} M x.2.2.1 * subalgebraOpens_29 0 M x.2.2.2 + subalgebraOpens_29 0 M x.2.2.1 * subalgebraOpens_29 {j, k} M x.2.2.2 +
            subalgebraOpens_29 {j} M x.2.2.1 * subalgebraOpens_29 {k} M x.2.2.2 + subalgebraOpens_29 {k} M x.2.2.1 * subalgebraOpens_29 {j} M x.2.2.2) := by
  obtain ⟨l, hl, H⟩ := prodCexpIdentity_2 hM h2 h
  refine ⟨l, hl, ?_, fun j k => ?_⟩
  · have key : (2 : subalgebraOpens_11 g) ^ g * subalgebraOpens_12 g (subalgebraOpens_9 0 M c) * subalgebraOpens_12 g (subalgebraOpens_9 0 M d) *
        (subalgebraOpens_54 0 M a * subalgebraOpens_54 0 M b) =
        ∑ x, algebraMap ℂ (subalgebraOpens_11 g) (l x) * subalgebraOpens_54 0 M x.1 * subalgebraOpens_54 0 M x.2.1 *
          (subalgebraOpens_12 g (subalgebraOpens_9 0 M x.2.2.1) * subalgebraOpens_12 g (subalgebraOpens_9 0 M x.2.2.2)) := by
      refine fEqG_25 fun x => ?_
      have hx : SiegelImpl (matrixInProof_68 fun t => x.1 (.inl t)) := x.2
      have H0 := congrArg (x.1 (.inr none) ^ 2 * ·)
        (H _ hx ((1 : ℂ) • fun j => x.1 (.inr (some j)))).1
      simp only [Finset.mul_sum] at H0
      simp only [map_mul, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply, subalgebraEqInr,
        valueEqInl]
      convert H0 using 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have := congrArg (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g)) key
    simp only [map_mul, map_sum, map_pow, map_ofNat, ← IsScalarTower.algebraMap_apply] at this
    exact this
  · have key : (2 : subalgebraOpens_11 g) ^ g * subalgebraOpens_12 g (subalgebraOpens_9 0 M c) * subalgebraOpens_12 g (subalgebraOpens_9 0 M d) *
        (subalgebraOpens_54 {j, k} M a * subalgebraOpens_54 0 M b + subalgebraOpens_54 0 M a * subalgebraOpens_54 {j, k} M b -
          subalgebraOpens_54 {j} M a * subalgebraOpens_54 {k} M b - subalgebraOpens_54 {k} M a * subalgebraOpens_54 {j} M b) =
        ∑ x, algebraMap ℂ (subalgebraOpens_11 g) (l x) * subalgebraOpens_54 0 M x.1 * subalgebraOpens_54 0 M x.2.1 *
          (subalgebraOpens_12 g (subalgebraOpens_9 {j, k} M x.2.2.1) * subalgebraOpens_12 g (subalgebraOpens_9 0 M x.2.2.2) +
            subalgebraOpens_12 g (subalgebraOpens_9 0 M x.2.2.1) * subalgebraOpens_12 g (subalgebraOpens_9 {j, k} M x.2.2.2) +
            subalgebraOpens_12 g (subalgebraOpens_9 {j} M x.2.2.1) * subalgebraOpens_12 g (subalgebraOpens_9 {k} M x.2.2.2) +
            subalgebraOpens_12 g (subalgebraOpens_9 {k} M x.2.2.1) * subalgebraOpens_12 g (subalgebraOpens_9 {j} M x.2.2.2)) := by
      refine fEqG_25 fun x => ?_
      have hx : SiegelImpl (matrixInProof_68 fun t => x.1 (.inl t)) := x.2
      have H2 := congrArg (x.1 (.inr none) ^ 2 * ·)
        ((H _ hx ((1 : ℂ) • fun j => x.1 (.inr (some j)))).2 j k)
      simp only [Finset.mul_sum] at H2
      simp only [map_mul, map_sum, map_pow, map_ofNat, map_add, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
        subalgebraEqInr, valueEqInl]
      convert H2 using 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have := congrArg (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g)) key
    simp only [map_mul, map_sum, map_pow, map_ofNat, map_add, map_sub, ← IsScalarTower.algebraMap_apply] at this
    exact this

theorem subalgebraEqSubalgebraOpens_4 (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : CharZeroDerivationRankGermData g M}
    (h : EvenCondition a b c d) :
    ∃ l : arithmeticAbelianHeights_277 g M → ℂ, (∀ x, l x ∈ subalgebraInProof_60 M) ∧
      ∑ x, algebraMap ℂ (SubalgebraOpensCarrier g) (l x) * subalgebraOpens_29 0 M x.1 * subalgebraOpens_29 0 M x.2.1 * subalgebraOpens_29 0 M x.2.2.1 *
        subalgebraOpens_29 0 M x.2.2.2 = 0 ∧
      ∀ j k : Fin g, (2 : SubalgebraOpensCarrier g) ^ g * subalgebraOpens_29 0 M c * subalgebraOpens_29 0 M d *
          (subalgebraOpens_29 {j} M a * subalgebraOpens_29 {k} M b + subalgebraOpens_29 {k} M a * subalgebraOpens_29 {j} M b) =
        ∑ x, algebraMap ℂ (SubalgebraOpensCarrier g) (l x) * subalgebraOpens_29 0 M x.1 * subalgebraOpens_29 0 M x.2.1 * subalgebraOpens_29 0 M x.2.2.1 *
          subalgebraOpens_29 {j, k} M x.2.2.2 := by
  obtain ⟨l, hl, H⟩ := subalgebraEqProdCexp hM h2 h
  refine ⟨l, hl, ?_, fun j k => ?_⟩
  · have key : ∑ x, algebraMap ℂ (subalgebraOpens g) (l x) * subalgebraOpens_9 0 M x.1 * subalgebraOpens_9 0 M x.2.1 *
        subalgebraOpens_9 0 M x.2.2.1 * subalgebraOpens_9 0 M x.2.2.2 = 0 := by
      refine fEqG_25 fun x => ?_
      simp only [map_mul, map_sum, map_zero, AlgHom.commutes, Algebra.algebraMap_self_apply, subalgebraEqMatrix_4]
      exact (H _ x.2).1
    have := congrArg (subalgebraOpens_7 g) key
    simp only [map_mul, map_sum, map_zero, AlgHom.commutes] at this
    exact this
  · have key : (2 : subalgebraOpens g) ^ g * subalgebraOpens_9 0 M c * subalgebraOpens_9 0 M d *
        (subalgebraOpens_9 {j} M a * subalgebraOpens_9 {k} M b + subalgebraOpens_9 {k} M a * subalgebraOpens_9 {j} M b) =
        ∑ x, algebraMap ℂ (subalgebraOpens g) (l x) * subalgebraOpens_9 0 M x.1 * subalgebraOpens_9 0 M x.2.1 *
          subalgebraOpens_9 0 M x.2.2.1 * subalgebraOpens_9 {j, k} M x.2.2.2 := by
      refine fEqG_25 fun x => ?_
      simp only [map_mul, map_sum, map_add, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
        subalgebraEqMatrix_4]
      exact (H _ x.2).2 j k
    have := congrArg (subalgebraOpens_7 g) key
    simp only [map_mul, map_sum, map_add, map_pow, map_ofNat, AlgHom.commutes] at this
    exact this

def subalgebraOpens_19 (M : ℕ) (e : CharZeroDerivationRankGermData g M) (t : arithmeticAbelianHeights_4 g) : SubalgebraOpensCarrier g :=
  subalgebraOpens_7 g (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (expInProof_5 M e))

@[simp]
theorem subalgebraOpensIdentity_3 (e : CharZeroDerivationRankGermData g M) : subalgebraOpens_19 M e none = subalgebraOpens_29 0 M e := by
  rw [subalgebraOpens_19, expInProof_5, Derivation.leibniz, subalgebraIdentity_5, subalgebraEqZero, ite_eq_left rfl,
    smul_zero, zero_add, smul_eq_mul, mul_one]
  rfl

@[simp]
theorem subalgebraOpensEqAlgebraMap (e : CharZeroDerivationRankGermData g M) (p : arithmeticAbelianHeights g) :
    subalgebraOpens_19 M e (some p) = algebraMapInProof_28 g * subalgebraOpens_22 g * subalgebraOpens_29 {p.1.1, p.1.2} M e := by
  rw [subalgebraOpens_19, expInProof_5, Derivation.leibniz, subalgebraIdentity_5, subalgebraEqSubalgebraOpens,
    ite_eq_right (Option.some_ne_none p), smul_zero, add_zero, smul_eq_mul, map_mul, map_smul, Algebra.smul_def]
  simp only [algebraMapInProof_28, subalgebraOpens_22, subalgebraOpens_29]
  rw [show (p.1.1 ::ₘ p.1.2 ::ₘ 0 : Multiset (Fin g)) = {p.1.1, p.1.2} from rfl]
  ring

def elimAlgebraMap_6 (M : ℕ) (a b : CharZeroDerivationRankGermData g M) (t : arithmeticAbelianHeights_4 g) : SubalgebraOpensCarrier g :=
  t.elim (2 * algebraMapSubalgebraOpens_5 0 M a * algebraMapSubalgebraOpens_5 0 M b) fun p =>
    algebraMapInProof_28 g * subalgebraOpens_22 g * arithmeticAbelianHeights_174 p.1.1 p.1.2 a b

def elimAlgebraMap_5 (M : ℕ) (a b : CharZeroDerivationRankGermData g M) (t : arithmeticAbelianHeights_4 g) : SubalgebraOpensCarrier g :=
  t.elim 0 fun p => algebraMapInProof_28 g * subalgebraOpens_22 g *
    (subalgebraOpens_29 {p.1.1} M a * subalgebraOpens_29 {p.1.2} M b + subalgebraOpens_29 {p.1.2} M a * subalgebraOpens_29 {p.1.1} M b)

variable {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]

variable (B M) in
def submoduleInProof_326 : Submodule B (arithmeticAbelianHeights_4 g → SubalgebraOpensCarrier g) := Submodule.span B (Set.range (subalgebraOpens_19 M))

variable (B M) in
def submoduleInProof_388 : Submodule B (arithmeticAbelianHeights_4 g → SubalgebraOpensCarrier g) :=
  Submodule.span B {v | ∃ a b : CharZeroDerivationRankGermData g M, ∃ w ∈ submoduleInProof_326 M B,
    v = (algebraMapSubalgebraOpens_5 0 M a * algebraMapSubalgebraOpens_5 0 M b) • w}

theorem evenCondition_2 {r e a b : CharZeroDerivationRankGermData g M} (ha : ArithmeticAbelianHeightsCondition_16 a r) (hb : ArithmeticAbelianHeightsCondition_16 b e) :
    EvenCondition r e a b := by
  intro j
  obtain ⟨h1, h2⟩ := ha j
  obtain ⟨h3, h4⟩ := hb j
  constructor <;> rw [Nat.even_iff] <;> omega

theorem InjectiveInjectiveAlgebraMapMinor.vMemN_2 {c : ℕ} {V : Type} [AddCommGroup V] [Module B V]
    (T : InjectiveInjectiveAlgebraMapMinor g M c B) {N : Submodule B V} {v : V} (r e : CharZeroDerivationRankGermData g M)
    (h : ∀ a b, ArithmeticAbelianHeightsCondition_16 a r → ArithmeticAbelianHeightsCondition_16 b e → (2 ^ g * T.null a * T.null b) • v ∈ N) : v ∈ N := by
  have key : ∀ (s : CharZeroDerivationRankGermData g M) (w : V), (∀ a, ArithmeticAbelianHeightsCondition_16 a s → T.null a • w ∈ N) → w ∈ N := by
    intro s w hw
    have hle : Ideal.span (T.null '' {a | ArithmeticAbelianHeightsCondition_16 a s}) ≤ N.comap (LinearMap.toSpanSingleton B V w) := by
      rw [Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simpa using hw a ha
    rw [T.hIdealEqTop_2 s, top_le_iff] at hle
    have h1 : (1 : B) ∈ N.comap (LinearMap.toSpanSingleton B V w) := hle ▸ Submodule.mem_top
    simpa using h1
  have h2 : (2 ^ g : B) • v ∈ N := key r _ fun a ha => key e _ fun b hb => by
    rw [smul_smul, smul_smul]
    convert h a b ha hb using 2
    ring
  obtain ⟨u, hu⟩ := T.isUnitInProof_5.pow g
  have h3 := N.smul_mem (↑u⁻¹ : B) h2
  rwa [← hu, smul_smul, Units.inv_mul, one_smul] at h3

theorem InjectiveInjectiveAlgebraMapMinor.algebraMapEqSubalgebraOpens_5 {c : ℕ} (T : InjectiveInjectiveAlgebraMapMinor g M c B) (a : CharZeroDerivationRankGermData g M) :
    algebraMap B (SubalgebraOpensCarrier g) (T.null a) = subalgebraOpens_22 g * subalgebraOpens_29 0 M a := by
  rw [T.hAlgebraMapEqSubalgebraOpens, expEqSubalgebraOpens_2]

theorem InjectiveInjectiveAlgebraMapMinor.subalgebraOpensMemSubmodule_2 {c : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (T : InjectiveInjectiveAlgebraMapMinor g M c B)
    (r e : CharZeroDerivationRankGermData g M) : subalgebraOpens_22 g • elimAlgebraMap_5 M r e ∈ submoduleInProof_326 M B := by
  refine T.vMemN_2 r e fun a b ha hb => ?_
  obtain ⟨l, hl, H0, H2⟩ := subalgebraEqSubalgebraOpens_4 hM h2 (evenCondition_2 ha hb)
  choose β hβ using fun x => T.algebraMapIdentity_19 hM (hl x)
  have heq : (2 ^ g * T.null a * T.null b) • (subalgebraOpens_22 g • elimAlgebraMap_5 M r e) =
      ∑ x, (β x * T.null x.1 * T.null x.2.1 * T.null x.2.2.1) • subalgebraOpens_19 M x.2.2.2 := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul, map_pow, map_ofNat, T.algebraMapEqSubalgebraOpens_5, hβ]
    cases t with
    | none =>
      have := congrArg (subalgebraOpens_22 g ^ 3 * ·) H0
      simp only [Finset.mul_sum, mul_zero] at this
      simp only [elimAlgebraMap_5, Option.elim_none, mul_zero, subalgebraOpensIdentity_3]
      refine (Eq.trans (Finset.sum_congr rfl fun x _ => ?_) this).symm
      ring
    | some p =>
      have := congrArg (subalgebraOpens_22 g ^ 4 * algebraMapInProof_28 g * ·) (H2 p.1.1 p.1.2)
      simp only [Finset.mul_sum] at this
      simp only [elimAlgebraMap_5, Option.elim_some, subalgebraOpensEqAlgebraMap]
      convert this using 1
      · ring
      · exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem InjectiveInjectiveAlgebraMapMinor.subalgebraOpensMemSubmodule {c : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (T : InjectiveInjectiveAlgebraMapMinor g M c B)
    (a b : CharZeroDerivationRankGermData g M) : (subalgebraOpens_22 g)⁻¹ • elimAlgebraMap_6 M a b ∈ submoduleInProof_388 M B := by
  refine T.vMemN_2 a b fun c₁ c₂ hc₁ hc₂ => ?_
  obtain ⟨l, hl, H0, H2⟩ := subalgebraEqAlgebraMap hM h2 (evenCondition_2 hc₁ hc₂)
  choose β hβ using fun x => T.algebraMapIdentity_19 hM (hl x)
  have hκ := subalgebraOpensNeZero_2 (g := g)
  have heq : (2 ^ g * T.null c₁ * T.null c₂) • ((subalgebraOpens_22 g)⁻¹ • elimAlgebraMap_6 M a b) =
      ∑ x, β x • ((algebraMapSubalgebraOpens_5 0 M x.1 * algebraMapSubalgebraOpens_5 0 M x.2.1) • (T.null x.2.2.1 • subalgebraOpens_19 M x.2.2.2 +
        T.null x.2.2.2 • subalgebraOpens_19 M x.2.2.1 + subalgebraOpens_22 g • elimAlgebraMap_5 M x.2.2.1 x.2.2.2)) := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul, map_pow, map_ofNat, T.algebraMapEqSubalgebraOpens_5, hβ]
    cases t with
    | none =>
      have := congrArg (2 * subalgebraOpens_22 g * ·) H0
      simp only [Finset.mul_sum] at this
      simp only [elimAlgebraMap_6, elimAlgebraMap_5, Option.elim_none, mul_zero, add_zero, subalgebraOpensIdentity_3]
      convert this using 1
      · field_simp
      · exact Finset.sum_congr rfl fun x _ => by ring
    | some p =>
      have := congrArg (subalgebraOpens_22 g ^ 2 * algebraMapInProof_28 g * ·) (H2 p.1.1 p.1.2)
      simp only [Finset.mul_sum] at this
      simp only [elimAlgebraMap_6, elimAlgebraMap_5, Option.elim_some, subalgebraOpensEqAlgebraMap]
      convert this using 1
      · field_simp
      · exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, x.2.1, _, ?_, rfl⟩)
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) (T.subalgebraOpensMemSubmodule_2 hM h2 _ _)

end Lift

end Arithmetic.AbelianHeights
