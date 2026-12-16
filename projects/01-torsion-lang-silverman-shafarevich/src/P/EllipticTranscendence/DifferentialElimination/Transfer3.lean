import Mathlib
import P.EllipticTranscendence.DifferentialElimination.PowerSeriesWithTop
import P.EllipticTranscendence.DifferentialElimination.AddValuationWithTop
import P.EllipticTranscendence.DifferentialElimination.CoeffXMulAdjoin
import P.EllipticTranscendence.DifferentialElimination.Bound
import P.EllipticTranscendence.DifferentialElimination.LamBind
import P.EllipticTranscendence.DifferentialElimination.LamHu
import P.EllipticTranscendence.DifferentialElimination.OneLeTwoPowSizeBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.M.SumUnivThreeCoeffMkTheory

open MvPolynomial IsogenyEstimates IsogenyEstimates.M IsogenyEstimates.E IsogenyEstimates.G IntermediateField IsogenyEstimates.M.AddChooseMulFactorialMulFactorialTheory

noncomputable section

section UltrafilterTendstoTendstoCharZero
variable {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier)

theorem intermediateFieldMembership_20 {j : Fin 10} (hj : j.val + 1 < z) : η j ∈ intermediateFieldInProof_26 z η :=
  IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩

theorem valueEqZero_912 (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier)
    (hS : ∀ j : Fin 10, j.val + 1 < z → d (η j) = 0) : ∀ x ∈ intermediateFieldInProof_26 z η, d x = 0 := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hS j hj
  | algebraMap c => exact d.map_algebraMap c
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem intermediateFieldMembership_8 (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier)
    (hS : ∀ j : Fin 10, j.val + 1 < z → d (η j) ∈ intermediateFieldInProof_26 z η) : ∀ x ∈ intermediateFieldInProof_26 z η, d x ∈ intermediateFieldInProof_26 z η := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hS j hj
  | algebraMap c => rw [d.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem existsDerivationIntermediateField_2 (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (hk : ∀ x ∈ intermediateFieldInProof_26 z η, d x = 0) :
    ∃ ddImpl : Derivation (intermediateFieldInProof_26 z η) FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier, ⇑ddImpl = ⇑d := by
  let L : FractionRingMvPolynomialCarrier →ₗ[intermediateFieldInProof_26 z η] FractionRingMvPolynomialCarrier :=
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, RingHom.id_apply,
          Algebra.smul_def]
        have : d (algebraMap (intermediateFieldInProof_26 z η) FractionRingMvPolynomialCarrier c) = 0 := hk _ c.2
        rw [this, mul_zero, add_zero] }
  exact ⟨Derivation.mk' L fun a b => d.leibniz a b, rfl⟩

theorem aevalCondition_9 (w : Fin 10) (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (hk : ∀ x ∈ intermediateFieldInProof_26 z η, d x ∈ intermediateFieldInProof_26 z η)
    (hσ : d (η w) ∈ intermediateFieldInProof_26 z η) : AevalCondition_12 (κ := intermediateFieldInProof_26 z η) (η w) (d.restrictScalars ℤ) := by
  intro p
  refine ⟨∑ j ∈ Finset.range (p.natDegree + 1),
    (Polynomial.C ⟨d (p.coeff j), hk _ (p.coeff j).2⟩ * Polynomial.X ^ j +
      Polynomial.C (p.coeff j * (j : intermediateFieldInProof_26 z η) * ⟨d (η w), hσ⟩) * Polynomial.X ^ (j - 1)), ?_⟩
  rw [Polynomial.aeval_eq_sum_range, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Derivation.coe_restrictScalars, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow,
    map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_natCast,
    Algebra.algebraMap_self, RingHom.id_apply, IntermediateField.algebraMap_apply]
  rw [show (algebraMap ℕ FractionRingMvPolynomialCarrier) j = (j : FractionRingMvPolynomialCarrier) from rfl]
  ring

theorem intermediateFieldIdentity_40 (w : Fin 10) (hw : w.val + 1 = z) :
    (IntermediateField.adjoin (intermediateFieldInProof_26 z η) {η w}).restrictScalars ℚ = intermediateFieldInProof_28 z η := by
  refine (IntermediateField.adjoin_adjoin_left ℚ (η '' {i : Fin 10 | i.val + 1 < z}) {η w}).trans ?_
  rw [intermediateFieldInProof_28]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff, relInProof_2]
  constructor
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨w, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    by_cases h : j.val + 1 < z
    · exact Or.inl ⟨j, h, rfl⟩
    · right; congr 1; ext; omega

omit [CharZero FractionRingMvPolynomialCarrier] in
theorem unfoldLeTransMap (nu : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ)) (e : ℕ) (d : Derivation ℤ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier)
    (h : ∀ f : FractionRingMvPolynomialCarrier, nu f ≤ nu (d f) + ((e : ℤ) : WithTop ℤ)) :
    ∀ (k : ℤ) (f : FractionRingMvPolynomialCarrier), WithTopCondition nu k f → WithTopCondition nu (k - e) (d f) := by
  intro k f hf
  unfold WithTopCondition at *
  have h1 := le_trans hf (h f)
  cases hdfImpl : nu (d f) with
  | top => exact le_top
  | coe b =>
    rw [hdfImpl, ← WithTop.coe_add] at h1
    have : k ≤ b + e := by exact_mod_cast h1
    exact_mod_cast (show k - e ≤ b by omega)

end UltrafilterTendstoTendstoCharZero

section Gen
variable {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier]

theorem withTopLeX_2 {k : ℤ} {x : WithTop ℤ} (h : ((k : ℤ) : WithTop ℤ) < x) : ((k + 1 : ℤ) : WithTop ℤ) ≤ x := by
  cases x with
  | top => exact le_top
  | coe b => have : k < b := by exact_mod_cast h
             exact_mod_cast (show k + 1 ≤ b by omega)

theorem intermediateFieldAlgebraMap_3 {z : ℕ} {η : Fin 10 → FractionRingMvPolynomialCarrier} {σ : FractionRingMvPolynomialCarrier} (nu : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ)) (π : FractionRingMvPolynomialCarrier)
    (hIntermediateFieldIdentity : AlgebraMapCondition_10 (κ := intermediateFieldInProof_26 z η) σ nu π) : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ FractionRingMvPolynomialCarrier c) = 0 := by
  intro c hc
  have := hIntermediateFieldIdentity.1 (algebraMap ℚ (intermediateFieldInProof_26 z η) c) (by simpa using hc)
  rwa [← IsScalarTower.algebraMap_apply] at this

theorem mvPolynomialAeval_16 {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → FractionRingMvPolynomialCarrier} (hG : IntermediateFieldAdjoinCondition_8 z δ ξ m η) (w : Fin 10)
    (hw : w.val + 1 = z) (nu : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ)) (π : FractionRingMvPolynomialCarrier)
    (hIntermediateFieldIdentity : AlgebraMapCondition_10 (κ := intermediateFieldInProof_26 z η) (η w) nu π) (p : MvPolynomial (Fin 10) ℤ) :
    WithTopCondition nu 0 (aeval η p) := by
  have hQ := intermediateFieldAlgebraMap_3 nu π hIntermediateFieldIdentity
  have hs : ∀ x ∈ subalgebraInProof_75 z η, 0 ≤ nu x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      by_cases h : j.val + 1 < z
      · exact IsogenyEstimates.G.ExistsLeastOfBddMapLtSumTheory.algebraMapNonneg_2 nu hIntermediateFieldIdentity.1 ⟨η j, intermediateFieldMembership_20 z η h⟩
      · have : j = w := Fin.ext (by simp [relInProof_2] at hj; omega)
        subst this; exact hIntermediateFieldIdentity.2.1
    | algebraMap c => exact IsogenyEstimates.G.ExistsLeastOfBddMapLtSumTheory.algebraMapNonneg_2 nu hQ c
    | add x y _ _ hx hy => exact le_trans (le_min hx hy) (nu.map_add x y)
    | mul x y _ _ hx hy => rw [nu.map_mul]; exact add_nonneg hx hy
  have hη : ∀ i, WithTopCondition nu 0 (η i) := fun i => by
    simpa [WithTopCondition] using IsogenyEstimates.G.ExistsLeastOfBddMapLtSumTheory.valueNonneg_111 nu (subalgebraInProof_75 z η) hs (hG.2.2.1 i)
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ FractionRingMvPolynomialCarrier a = algebraMap ℚ FractionRingMvPolynomialCarrier (a : ℚ) by simp]
    exact algebraMapInProof_39 nu hQ _
  | add p q hp hq => rw [map_add]; exact mapLeAdd nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X]; simpa using algebraMapInProof_3 nu hp (hη n)

theorem transfer {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → FractionRingMvPolynomialCarrier} (hG : IntermediateFieldAdjoinCondition_8 z δ ξ m η)
    (G : MvPolynomial (Fin 10) ℤ) (h : aeval η G = 0) : aeval ξ G = 0 := by
  have := hG.2.2.2.2.2.2 (map (algebraMap ℤ ℚ) G)
  rw [aeval_map_algebraMap, aeval_map_algebraMap] at this
  exact this h

theorem algebraMapIdentity_80 (p : CharpolyCarrier ℤ) : map (algebraMap ℤ ℚ) (D ℤ p) = D ℚ (map (algebraMap ℤ ℚ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : D ℤ (C a : CharpolyCarrier ℤ) = 0 := by
      rw [show (C a : CharpolyCarrier ℤ) = algebraMap ℤ (CharpolyCarrier ℤ) a from rfl, Derivation.map_algebraMap]
    have h2 : D ℚ (C (algebraMap ℤ ℚ a) : CharpolyCarrier ℚ) = 0 := by
      rw [show (C (algebraMap ℤ ℚ a) : CharpolyCarrier ℚ) = algebraMap ℚ (CharpolyCarrier ℚ) (algebraMap ℤ ℚ a) from rfl,
        Derivation.map_algebraMap]
    rw [h1, map_zero, map_C, h2]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p n hp =>
    have hX : map (algebraMap ℤ ℚ) (D ℤ (X n)) = D ℚ (X n) := by
      fin_cases n <;> simp [powIdentity_191]
    rw [Derivation.leibniz, map_add, map_mul, map_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hX, hp, map_X]

theorem aevalIdentity_873 (y : Fin 5 → FractionRingMvPolynomialCarrier) (j : ℕ) (i : Fin 5) :
    aeval y ((D ℤ)^[j] (X i)) = aeval y ((D ℚ)^[j] (X i)) := by
  have : ∀ p : CharpolyCarrier ℤ, map (algebraMap ℤ ℚ) ((D ℤ)^[j] p) = (D ℚ)^[j] (map (algebraMap ℤ ℚ) p) := by
    induction j with
    | zero => intro p; rfl
    | succ j ih => intro p; rw [Function.iterate_succ_apply', algebraMapIdentity_80, ih, Function.iterate_succ_apply']
  rw [← aeval_map_algebraMap ℚ, this, map_X]

theorem aevalEqAevalLam (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (μ : ℕ) (i : Fin 5) :
    aeval η (bind₁ lam (mvPolynomialInProof_156 μ i)) / (μ.factorial : FractionRingMvPolynomialCarrier) =
      aevalLam_2 lam η i - ev (aevalLam lam η) (aevalLamLam lam η) μ (powerSeries_13 (X i)) := by
  have hf : (μ.factorial : FractionRingMvPolynomialCarrier) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hf]
  simp only [mvPolynomialInProof_156, ev, powerSeries_13, map_sub, map_mul, map_sum, map_pow, map_natCast, mvPolynomialInProof_173, mvPolynomialInProof_74,
    bind₁_X_right, PowerSeries.coeff_mk, map_smul, aeval_bind₁, aeval_X, aevalLam_2, aevalLam, aevalLamLam]
  rw [sub_mul, Finset.sum_mul]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j.factorial ∣ μ.factorial :=
      Nat.factorial_dvd_factorial (by simpa [Nat.lt_succ_iff] using hj)
    have castGt_2 : (j.factorial : FractionRingMvPolynomialCarrier) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.cast_div hj' castGt_2, aevalIdentity_873, Algebra.smul_def, map_inv₀, map_natCast]
    field_simp
    rw [mul_comm]; rfl

theorem aevalIdentity_855 (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (η : Fin 10 → FractionRingMvPolynomialCarrier) (p : MvPolynomial (Fin 10) ℤ) :
    d (aeval η p) = ∑ j, aeval η (pderiv j p) * d (η j) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ FractionRingMvPolynomialCarrier a = algebraMap ℚ FractionRingMvPolynomialCarrier (a : ℚ) by simp, d.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [Derivation.leibniz, pderiv_X, map_add, map_mul, smul_eq_mul, aeval_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · exact Finset.sum_congr rfl fun j _ => by ring

end Gen

section Main
open IsogenyEstimates.M.AdjugateFinThreeAtLeastTwoTheory

theorem lamHn (fintInProof_3 : IsogenyEstimates.E.CharZeroMvPolynomialCondition_34) (fintInProof_2 : IsogenyEstimates.E.CharZeroLamCondition_5) (fintInProof : IsogenyEstimates.E.CharZeroLamCondition_2) (fintInProof_4 : IsogenyEstimates.M.CharZeroLamCondition_4) :
    IsogenyEstimates.M.NumberFieldValuationCondition_2 := by
  intro F _ _ y q polynomialEval_19 hGLeMul_2 cardLeOfAddLeRight z δ ξ lam mu m hδ hz hSt FractionRingMvPolynomialCarrier _ _ η d errInProof_16 hr0 hSpanGtWithLp w hw hDistBound_9 i hi n n'
    hn hn' hn0Impl nu π hIntermediateFieldIdentity hPowBound_97
  by_contra H
  push_neg at H
  set Y := aevalLam lam η with differentiableOnBall_3
  set Q := aevalLam_2 lam η with hNatDegreeLeN_2
  have hQ := intermediateFieldAlgebraMap_3 nu π hIntermediateFieldIdentity
  have hO := mvPolynomialAeval_16 errInProof_16 w hw nu π hIntermediateFieldIdentity
  have hy : ∀ j, WithTopCondition nu 0 (Y j) := fun j => hO _
  have hq : ∀ j, WithTopCondition nu 0 (Q j) := fun j => hO _
  have hr : ∀ Z : Fin 5 → FractionRingMvPolynomialCarrier, aeval Z (tendstoGtAtTop ℤ) = 0 → 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 := by
    intro Z h; simp [tendstoGtAtTop, charpolyCarrier, YaImpl] at h; linear_combination h
  have hryImpl := hr Y hr0.1
  have hrq := hr Q hr0.2
  have hNeInProof : ∀ Z : Fin 5 → FractionRingMvPolynomialCarrier, 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 → Z 0 ≠ 0 ∧ Z 0 ≠ 1 := by
    intro Z hZImpl
    exact ⟨fun h => by rw [h] at hZImpl; simp at hZImpl, fun h => by rw [h] at hZImpl; simp at hZImpl⟩
  have ht : WithTopCondition nu 1 (Q 0 - Y 0) := by
    have h0 : ((0 : ℤ) : WithTop ℤ) < nu (Q 0 - Y 0) := hPowBound_97
    have := withTopLeX_2 h0
    simpa [WithTopCondition] using this
  have hg : ∀ j ∈ ({2, 3, 4} : Finset (Fin 5)),
      WithTopCondition nu ((relInProof δ : ℕ) + 1) (ev Y (Q 0 - Y 0) (relInProof δ) (powerSeries_13 (X j)) - Q j) := by
    intro j hj
    have h1 := H j hj
    rw [aevalEqAevalLam] at h1
    have h3 := unfoldMapNeg nu (withTopLeX_2 (k := ((relInProof δ : ℕ) : ℤ)) (by exact_mod_cast h1))
    rw [neg_sub] at h3
    exact h3
  have hwz : w.val < z := by omega
  have complexInProof_8 : ∀ x ∈ intermediateFieldInProof_26 z η, d w x = 0 := valueEqZero_912 z η (d w) fun j hj => by
    rw [hSpanGtWithLp w hwz j (by omega), if_neg (fun h => by subst h; omega)]
  obtain ⟨ddImpl, hdd⟩ := existsDerivationIntermediateField_2 z η (d w) complexInProof_8
  have hσ1 : d w (η w) = 1 := by rw [hSpanGtWithLp w hwz w hwz, if_pos rfl]
  have htrImpl : Transcendental (intermediateFieldInProof_26 z η) (η w) :=
    IsogenyEstimates.M.AddValuationWithTopTheory.transcendentalInProof_22 ddImpl (by rw [hdd, hσ1]; exact one_ne_zero)
  have mulIdentity_8 := intermediateFieldIdentity_40 z η w hw
  have hfin : FiniteDimensional (IntermediateField.adjoin (intermediateFieldInProof_26 z η) {η w}) FractionRingMvPolynomialCarrier := by
    have h := errInProof_16.2.2.2.2.1; rw [← mulIdentity_8] at h; exact h
  have hrank : Module.finrank (IntermediateField.adjoin (intermediateFieldInProof_26 z η) {η w}) FractionRingMvPolynomialCarrier ≤ matrixZMod δ := by
    have h := errInProof_16.2.2.2.2.2.1; rw [← mulIdentity_8] at h; exact h
  set e := Module.finrank (IntermediateField.adjoin (intermediateFieldInProof_26 z η) {η w}) FractionRingMvPolynomialCarrier
  have hbdImpl : ∀ j : Fin 10, j.val < z → ∀ (k : ℤ) (f : FractionRingMvPolynomialCarrier), WithTopCondition nu k f → WithTopCondition nu (k - e) (d j f) := by
    intro j hj
    have hgen : ∀ l : Fin 10, l.val + 1 < z → d j (η l) ∈ intermediateFieldInProof_26 z η := fun l hl => by
      rw [hSpanGtWithLp j hj l (by omega)]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    have hσ : d j (η w) ∈ intermediateFieldInProof_26 z η := by
      rw [hSpanGtWithLp j hj w hwz]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    exact unfoldLeTransMap nu e ((d j).restrictScalars ℤ)
      (IsogenyEstimates.G.hpresAdjoin (intermediateFieldInProof_26 z η) FractionRingMvPolynomialCarrier (η w) htrImpl hfin nu π hIntermediateFieldIdentity _
        (aevalCondition_9 z η w (d j) (intermediateFieldMembership_8 z η (d j) hgen) hσ))
  have hD2Impl : ∀ (Z : Fin 5 → F) (selImpl : Fin 5 → Fin 10), (∀ j, aeval ξ (lam (selImpl j)) = Z j) →
      aeval Z (HasDerivAtCondition_2 ℤ) ≠ 0 → aeval η (bind₁ (fun j => lam (selImpl j)) (HasDerivAtCondition_2 ℤ)) ≠ 0 := by
    intro Z selImpl hZImpl hne0 h0
    apply hne0
    have := transfer errInProof_16 _ h0
    rw [aeval_bind₁] at this
    have hf : (fun j => aeval ξ (lam (selImpl j))) = Z := funext hZImpl
    rwa [hf] at this
  have hAevalEqAppendLeft : ∀ j, aeval ξ (lam (Fin.castAdd 5 j)) = y j := fun j => by rw [hSt.2.2.1]; exact Fin.append_left y q j
  have hAevalIdentity_10 : ∀ j, aeval ξ (lam (Fin.natAdd 5 j)) = q j := fun j => by
    rw [hSt.2.2.1]; exact Fin.append_right y q j
  have hCastAddIdentity_4 := hD2Impl y (Fin.castAdd 5) hAevalEqAppendLeft polynomialEval_19.2
  have hNatAddIdentity := hD2Impl q (Fin.natAdd 5) hAevalIdentity_10 hGLeMul_2.2
  have hAevalNeAevalBind : aeval Y (HasDerivAtCondition_2 ℤ) ≠ 0 := by rw [aeval_bind₁] at hCastAddIdentity_4; exact hCastAddIdentity_4
  have hAevalNeAevalBind_2 : aeval Q (HasDerivAtCondition_2 ℤ) ≠ 0 := by rw [aeval_bind₁] at hNatAddIdentity; exact hNatAddIdentity
  have htne : Q 0 - Y 0 ≠ 0 := by
    intro h0; apply cardLeOfAddLeRight
    have := transfer errInProof_16 (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) (by rw [map_sub]; exact h0)
    rw [map_sub, hAevalEqAppendLeft, hAevalIdentity_10] at this; exact this
  have hΔ : aeval η (mvPolynomialInProof_54 z m) ≠ 0 := by
    intro h0
    have := transfer errInProof_16 _ h0
    simp only [mvPolynomialInProof_54, map_prod] at this
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.1 this
    exact (hSt.2.2.2.2 j (by simpa [univFilter_8] using hj)).2 hj0
  have hIdealGtElim : mvPolynomialEqDet z lam m η ≠ 0 := mul_ne_zero (mul_ne_zero hΔ hAevalNeAevalBind) hAevalNeAevalBind_2
  obtain ⟨nlImpl, hnl, -⟩ := IsogenyEstimates.M.matrixAeval_5 FractionRingMvPolynomialCarrier (d w) Y hAevalNeAevalBind
  have hC := fintInProof_2 F FractionRingMvPolynomialCarrier z δ ξ lam mu m η (by omega) hSt.2.1 hSt.2.2.2.1 errInProof_16 hIdealGtElim
  have addEqSubmodule : ∀ k φ ψ, φ ∈ frameInProof z δ lam m η k → ψ ∈ frameInProof z δ lam m η k → φ + ψ ∈ frameInProof z δ lam m η k :=
    fun k φ ψ h1 h2 => ((hC.1 k).2 φ ψ h1 h2).1
  have hFrameIdentity_17 : ∀ k φ, φ ∈ frameInProof z δ lam m η k → -φ ∈ frameInProof z δ lam m η k :=
    fun k φ h => ((hC.1 k).2 φ φ h h).2
  have finrankBound_27 : ∀ k φ ψ, φ ∈ frameInProof z δ lam m η k → ψ ∈ frameInProof z δ lam m η k → φ - ψ ∈ frameInProof z δ lam m η k :=
    fun k φ ψ h1 h2 => by rw [sub_eq_add_neg]; exact addEqSubmodule k _ _ h1 (hFrameIdentity_17 k _ h2)
  have hFrameIdentity_14 : ∀ k, (0 : FractionRingMvPolynomialCarrier) ∈ frameInProof z δ lam m η k := fun k => (hC.1 k).1
  have submoduleMatrixClosedConditionSubset : ∀ k k' φ, k ≤ k' → φ ∈ frameInProof z δ lam m η k → φ ∈ frameInProof z δ lam m η k' :=
    fun k k' φ h hφ => hC.2.2.1 k k' h hφ
  have mulEqSubmodule : ∀ k k' k'' φ ψ, φ ∈ frameInProof z δ lam m η k → ψ ∈ frameInProof z δ lam m η k' → k + k' ≤ k'' →
      φ * ψ ∈ frameInProof z δ lam m η k'' := fun k k' k'' φ ψ h1 h2 h3 => submoduleMatrixClosedConditionSubset _ _ _ h3 (hC.2.1 k k' φ ψ h1 h2)
  have hFrameIdentity_26 : ∀ k φ, φ ∈ frameInProof z δ lam m η k → ddImpl φ ∈ frameInProof z δ lam m η (k + 2) := fun k φ h => by
    rw [hdd]; exact hC.2.2.2 (d w) w hwz (hSpanGtWithLp w hwz) k φ h
  have hAlgebraMapIdentity_261 : ∀ (c : ℚ) k, algebraMap ℚ FractionRingMvPolynomialCarrier c ∈ frameInProof z δ lam m η k := fun c k =>
    submoduleMatrixClosedConditionSubset 0 k _ (Nat.zero_le _) ⟨C c, by simp, by simp⟩
  have hLamLeOne : ∀ j, (lam j).totalDegree ≤ 1 := fun j => (hSt.2.1.1 j).1.totalDegree_le
  have hTotalDegreeEqBy_18 : (HasDerivAtCondition_2 ℤ).totalDegree ≤ 3 := by
    unfold HasDerivAtCondition_2 charpolyCarrier_4 charpolyCarrier_3; exact le_trans (totalDegreeLeMax (derivativeEqZero 3 (diagonalEqSubmoduleZMod _)) (derivativeEqZero 2 (diagonalEqSubmoduleZMod _))) (by norm_num)
  have hTotalDegreeLePow_2 : (mvPolynomialInProof_54 z m).totalDegree ≤ 10 * δ := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun j hj =>
      ((IsogenyEstimates.E.ConvexHalfSpaceGtIsConstantOrIsTheory.pderivEqZero j (m j)).trans (Nat.sub_le _ _)).trans
        (hSt.2.2.2.1 j (by simpa [univFilter_8] using hj)).2.1) ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hby : (bind₁ (fun j => lam (Fin.castAdd 5 j)) (HasDerivAtCondition_2 ℤ)).totalDegree ≤ 3 :=
    (bindLeTotalDegree_2 _ (fun j => hLamLeOne _) _).trans hTotalDegreeEqBy_18
  have hbq : (bind₁ (fun j => lam (Fin.natAdd 5 j)) (HasDerivAtCondition_2 ℤ)).totalDegree ≤ 3 :=
    (bindLeTotalDegree_2 _ (fun j => hLamLeOne _) _).trans hTotalDegreeEqBy_18
  set mvPolynomialBind_3 := mvPolynomialInProof_54 z m * bind₁ (fun j => lam (Fin.castAdd 5 j)) (HasDerivAtCondition_2 ℤ) *
    bind₁ (fun j => lam (Fin.natAdd 5 j)) (HasDerivAtCondition_2 ℤ) with bindLam
  have hAevalEqLam : aeval η mvPolynomialBind_3 = mvPolynomialEqDet z lam m η := by
    simp only [bindLam, map_mul, aeval_bind₁, mvPolynomialEqDet]; rfl
  have hTotalDegreeIdentity_16 : mvPolynomialBind_3.totalDegree ≤ 10 * δ + 6 := (totalDegreeEqAeval_4 (totalDegreeEqAeval_4 hTotalDegreeLePow_2 hby) hbq).trans (by omega)
  have fint : ∀ p : MvPolynomial (Fin 10) ℤ, p.totalDegree ≤ 19 * δ → aeval η p ∈ frameInProof z δ lam m η 1 := by
    intro p hp
    refine ⟨map (algebraMap ℤ ℚ) (p * mvPolynomialBind_3), (degBoundInProof_7 _ _).trans ((totalDegreeEqAeval_4 hp hTotalDegreeIdentity_16).trans (by omega)), ?_⟩
    rw [aeval_map_algebraMap, map_mul, hAevalEqLam, pow_one, mul_div_assoc, div_self hIdealGtElim, mul_one]
  have hHahnSeriesIdentity : Y 1 ∈ frameInProof z δ lam m η 1 := fint _ ((hLamLeOne _).trans (by omega))
  have hQ1Impl : Q 1 ∈ frameInProof z δ lam m η 1 := fint _ ((hLamLeOne _).trans (by omega))
  have ht1Impl : Q 0 - Y 0 ∈ frameInProof z δ lam m η 1 := by
    have := fint (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) ((totalDegreeLeMax (hLamLeOne _) (hLamLeOne _)).trans (by omega))
    rwa [map_sub] at this
  have hAevalEqBy_20 : aeval Q (HasDerivAtCondition_2 ℤ) ∈ frameInProof z δ lam m η 1 := by
    have := fint _ (hbq.trans (by omega)); rwa [aeval_bind₁] at this
  choose G hG using fintInProof_3 F FractionRingMvPolynomialCarrier z δ ξ m η (d w) w (by omega) hSt.2.2.2.1 errInProof_16 hΔ hwz (hSpanGtWithLp w hwz)
  have hderImpl : ∀ p : MvPolynomial (Fin 10) ℤ, p.totalDegree ≤ 1 → ddImpl (aeval η p) ∈ frameInProof z δ lam m η 1 := by
    intro p hp
    refine ⟨(∑ j, map (algebraMap ℤ ℚ) (pderiv j p) * G j) *
      map (algebraMap ℤ ℚ) (bind₁ (fun j => lam (Fin.castAdd 5 j)) (HasDerivAtCondition_2 ℤ) *
        bind₁ (fun j => lam (Fin.natAdd 5 j)) (HasDerivAtCondition_2 ℤ)), ?_, ?_⟩
    · refine (totalDegreeEqAeval_4 ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ =>
        totalDegreeEqAeval_4 ((degBoundInProof_7 _ _).trans ((IsogenyEstimates.E.ConvexHalfSpaceGtIsConstantOrIsTheory.pderivEqZero j p).trans (Nat.sub_le _ _)))
          (hG j).1)) ((degBoundInProof_7 _ _).trans (totalDegreeEqAeval_4 hby hbq))).trans ?_
      nlinarith
    · rw [pow_one, eq_div_iff hIdealGtElim, ← hAevalEqLam, hdd, aevalIdentity_855]
      simp only [bindLam, map_mul, map_sum, aeval_map_algebraMap, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (hG j).2]; ring
  have hFrameIdentity_23 : ddImpl (Y 0) ∈ frameInProof z δ lam m η 1 := hderImpl _ (hLamLeOne _)
  have hFrameIdentity_5 : ddImpl (Q 0) ∈ frameInProof z δ lam m η 1 := hderImpl _ (hLamLeOne _)
  have hBK : ∀ Z : Fin 5 → FractionRingMvPolynomialCarrier, 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 → Z 1 ∈ frameInProof z δ lam m η 1 →
      ∀ a b, matrixInProof_135 (Z 0) a b ∈ frameInProof z δ lam m η 1 := by
    intro Z hZImpl hZ1 a b
    rw [← aevalIdentity_279 nu hQ hZImpl]
    have hc : Z 1 * Z 0 * (Z 0 - 1) = 1 / 2 := by linear_combination hZImpl / 2
    have h2 : (2 : FractionRingMvPolynomialCarrier) ∈ frameInProof z δ lam m η 0 := by simpa using hAlgebraMapIdentity_261 2 0
    have hh : (2⁻¹ : FractionRingMvPolynomialCarrier) ∈ frameInProof z δ lam m η 1 := by simpa using hAlgebraMapIdentity_261 2⁻¹ 1
    have h1 : (1 : FractionRingMvPolynomialCarrier) ∈ frameInProof z δ lam m η 1 := by simpa using hAlgebraMapIdentity_261 1 1
    fin_cases a <;> fin_cases b <;> simp [matrixInProof_129, matrixInProof_162, YaImpl, ratFunc_6, charpolyCarrier, hc] <;>
      (first | exact hFrameIdentity_14 1 | exact hZ1 | exact hFrameIdentity_17 1 _ hh | exact hFrameIdentity_17 1 _ h1 |
        exact mulEqSubmodule 0 1 1 _ _ h2 hZ1 (by norm_num))
  have hBy := hBK Y hryImpl hHahnSeriesIdentity
  have hQExpansionIdentity := hBK Q hrq hQ1Impl
  have hnab : ∀ Z : Fin 5 → FractionRingMvPolynomialCarrier, (∀ a b, matrixInProof_135 (Z 0) a b ∈ frameInProof z δ lam m η 1) → ddImpl (Z 0) ∈ frameInProof z δ lam m η 1 →
      ∀ k (v : Fin 3 → FractionRingMvPolynomialCarrier), (∀ r, v r ∈ frameInProof z δ lam m η k) → ∀ r, matrixMulVec ddImpl (Z 0) v r ∈ frameInProof z δ lam m η (k + 2) := by
    intro Z hB hd0Impl k v hvImpl r
    simp only [matrixMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine finrankBound_27 _ _ _ (hFrameIdentity_26 k _ (hvImpl r)) (mulEqSubmodule 1 (k + 1) _ _ _ hd0Impl (addEqSubmodule _ _ _ (addEqSubmodule _ _ _
      (mulEqSubmodule 1 k _ _ _ (hB r 0) (hvImpl 0) (by omega)) (mulEqSubmodule 1 k _ _ _ (hB r 1) (hvImpl 1) (by omega)))
      (mulEqSubmodule 1 k _ _ _ (hB r 2) (hvImpl 2) (by omega))) (by omega))
  have hMatrixIdentity_5 : ∀ (M : Matrix (Fin 3) (Fin 3) FractionRingMvPolynomialCarrier) (mvPolynomialInProof k1Impl k2Impl : ℕ), (∀ a, M a 0 ∈ frameInProof z δ lam m η mvPolynomialInProof) →
      (∀ a, M a 1 ∈ frameInProof z δ lam m η k1Impl) → (∀ a, M a 2 ∈ frameInProof z δ lam m η k2Impl) →
      M.det ∈ frameInProof z δ lam m η (mvPolynomialInProof + k1Impl + k2Impl) := by
    intro M mvPolynomialInProof k1Impl k2Impl h0 h1 h2
    have t3Impl : ∀ (x y u : FractionRingMvPolynomialCarrier) (isNonarchimedeanFactorial cardFactorial toSubringInProof : ℕ), x ∈ frameInProof z δ lam m η isNonarchimedeanFactorial → y ∈ frameInProof z δ lam m η cardFactorial →
        u ∈ frameInProof z δ lam m η toSubringInProof → isNonarchimedeanFactorial + cardFactorial + toSubringInProof = mvPolynomialInProof + k1Impl + k2Impl → x * y * u ∈ frameInProof z δ lam m η (mvPolynomialInProof + k1Impl + k2Impl) :=
      fun x y u isNonarchimedeanFactorial cardFactorial toSubringInProof hx hy hu he => mulEqSubmodule (isNonarchimedeanFactorial + cardFactorial) toSubringInProof _ _ _ (mulEqSubmodule isNonarchimedeanFactorial cardFactorial _ _ _ hx hy le_rfl) hu (by omega)
    rw [Matrix.det_fin_three]
    refine finrankBound_27 _ _ _ (addEqSubmodule _ _ _ (addEqSubmodule _ _ _ (finrankBound_27 _ _ _ (finrankBound_27 _ _ _ ?_ ?_) ?_) ?_) ?_) ?_
    · exact t3Impl _ _ _ mvPolynomialInProof k1Impl k2Impl (h0 0) (h1 1) (h2 2) rfl
    · exact t3Impl _ _ _ mvPolynomialInProof k2Impl k1Impl (h0 0) (h2 1) (h1 2) (by omega)
    · exact t3Impl _ _ _ k1Impl mvPolynomialInProof k2Impl (h1 0) (h0 1) (h2 2) (by omega)
    · exact t3Impl _ _ _ k1Impl k2Impl mvPolynomialInProof (h1 0) (h2 1) (h0 2) (by omega)
    · exact t3Impl _ _ _ k2Impl mvPolynomialInProof k1Impl (h2 0) (h0 1) (h1 2) (by omega)
    · exact t3Impl _ _ _ k2Impl k1Impl mvPolynomialInProof (h2 0) (h1 1) (h0 2) (by omega)
  have hMaxEqMaxLe := fintInProof_4 F (appendInProof y q) z δ ξ lam mu m FractionRingMvPolynomialCarrier η (d i) i hδ hSt errInProof_16 hIdealGtElim hi (hSpanGtWithLp i hi)
  have hAddBound_16 : ∀ r, n r ∈ frameInProof z δ lam m η 1 := hMaxEqMaxLe.1 n hn
  have hFrameEqHn : ∀ r, n' r ∈ frameInProof z δ lam m η 1 := hMaxEqMaxLe.2 n' hn'
  have c1 := hnab Y hBy hFrameIdentity_23 1 n hAddBound_16
  have c2 := hnab Y hBy hFrameIdentity_23 _ _ c1
  have c3Impl := hnab Y hBy hFrameIdentity_23 _ _ c2
  have hCardEqGcongr := hnab Q hQExpansionIdentity hFrameIdentity_5 1 n' hFrameEqHn
  have hAddEqBy := hnab Q hQExpansionIdentity hFrameIdentity_5 _ _ hCardEqGcongr
  have hDistEqBy := hnab Q hQExpansionIdentity hFrameIdentity_5 _ _ hAddEqBy
  have hDetIdentity_26 : (matrixInProof_256 ddImpl (Y 0) n).det ∈ frameInProof z δ lam m η 9 :=
    hMatrixIdentity_5 _ 1 3 5 (fun a => by simpa [matrixInProof_256] using hAddBound_16 a) (fun a => by simpa [matrixInProof_256] using c1 a)
      (fun a => by simpa [matrixInProof_256] using c2 a)
  have hDet_2 : ∀ r, ((matrixInProof_256 ddImpl (Y 0) n).det • matrixMulVec ddImpl (Q 0) (matrixMulVec ddImpl (Q 0) (matrixMulVec ddImpl (Q 0) n')) -
      (matrixInProof_256 ddImpl (Q 0) n').mulVec ((matrixInProof_256 ddImpl (Y 0) n).adjugate.mulVec
        (matrixMulVec ddImpl (Y 0) (matrixMulVec ddImpl (Y 0) (matrixMulVec ddImpl (Y 0) n))))) r ∈ frameInProof z δ lam m η 16 := by
    intro r
    rw [← Matrix.cramer_eq_adjugate_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cramer_apply]
    refine finrankBound_27 _ _ _ (mulEqSubmodule 9 7 _ _ _ hDetIdentity_26 (hDistEqBy r) le_rfl) (addEqSubmodule _ _ _ (addEqSubmodule _ _ _ ?_ ?_) ?_)
    · refine mulEqSubmodule 1 15 _ _ _ (by simpa [matrixInProof_256] using hFrameEqHn r) (hMatrixIdentity_5 _ 7 3 5 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, matrixInProof_256] <;> first | exact c3Impl a | exact c1 a | exact c2 a
    · refine mulEqSubmodule 3 13 _ _ _ (by simpa [matrixInProof_256] using hCardEqGcongr r) (hMatrixIdentity_5 _ 1 7 5 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, matrixInProof_256] <;> first | exact c3Impl a | exact hAddBound_16 a | exact c2 a
    · refine mulEqSubmodule 5 11 _ _ _ (by simpa [matrixInProof_256] using hAddEqBy r) (hMatrixIdentity_5 _ 1 3 7 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, matrixInProof_256] <;> first | exact c3Impl a | exact hAddBound_16 a | exact c1 a
  have hε := fintInProof F FractionRingMvPolynomialCarrier z δ ξ lam mu m η w hw hδ hSt.2.1 hSt.2.2.2.1 errInProof_16 hIdealGtElim nu π hIntermediateFieldIdentity
  have memComplSingletonIff : ∀ φ (k : ℕ), φ ∈ frameInProof z δ lam m η k → k ≤ 20 → φ ≠ 0 →
      ((-(relInProof_6 δ : ℤ) : ℤ) : WithTop ℤ) ≤ nu φ ∧ nu φ ≤ (((relInProof_6 δ : ℕ) : ℤ) : WithTop ℤ) :=
    fun φ k h hk hNeInProof => hε φ (submoduleMatrixClosedConditionSubset k 20 φ hk h) hNeInProof
  have hnb : ∀ r, WithTopCondition nu (-((relInProof_6 δ : ℕ) : ℤ)) (n r) := by
    intro r
    by_cases h0 : n r = 0
    · rw [h0]; exact genInProof_2 nu _
    · exact (memComplSingletonIff _ 1 (hAddBound_16 r) (by norm_num) h0).1
  have hsetImpl : UltrafilterTendstoTendstoCharZero (η w) ddImpl (Y 0) := ⟨htrImpl, hfin, by rw [hdd]; exact hDistBound_9, (hNeInProof Y hryImpl).1, (hNeInProof Y hryImpl).2⟩
  have hdet0 := IsogenyEstimates.M.coeffXMulAdjoin (intermediateFieldInProof_26 z η) FractionRingMvPolynomialCarrier (η w) ddImpl (Y 0) hsetImpl n hn0Impl
  have hAevalIdentity_132 : aeval Q (HasDerivAtCondition_2 ℚ) = aeval Q (HasDerivAtCondition_2 ℤ) := by simp [HasDerivAtCondition_2, charpolyCarrier_4, charpolyCarrier_3]
  have hrk : e ≤ δ ^ 10 := hrank
  have hμ : δ ^ 28 = δ * δ ^ 27 := by ring
  have hPowEqPowLePowRight_119 : δ ^ 10 ≤ δ ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine htdefLeTrans nu hQ ddImpl π hIntermediateFieldIdentity.2.2 hy hq ht hryImpl hrq (relInProof δ) ?_ hg (d i) (d w) hdd.symm e (relInProof_6 δ)
    (relInProof_6 δ) (relInProof_6 δ) (relInProof_6 δ) (relInProof_6 δ) (hbdImpl i hi) (hbdImpl w hwz) n n' nlImpl hn hn' hnl hnb ?_ ?_ hdet0
    ?_ ?_ ?_ ?_
  · unfold relInProof; exact le_trans (by omega) (Nat.le_self_pow (by norm_num) δ)
  · rw [hAevalIdentity_132]; exact_mod_cast (memComplSingletonIff _ 1 hAevalEqBy_20 (by norm_num) hAevalNeAevalBind_2).2
  · exact_mod_cast (memComplSingletonIff _ 1 ht1Impl (by norm_num) htne).2
  · exact_mod_cast (memComplSingletonIff _ 9 hDetIdentity_26 (by norm_num) hdet0).2
  · intro r hValueNonneg_54; exact_mod_cast (memComplSingletonIff _ 16 (hDet_2 r) (by norm_num) hValueNonneg_54).2
  · intro Ψ hΨ
    exact IsogenyEstimates.M.adjoinInProof (intermediateFieldInProof_26 z η) FractionRingMvPolynomialCarrier (η w) ddImpl (Y 0) (Q 0) hsetImpl (hNeInProof Q hrq).1 (hNeInProof Q hrq).2 Ψ hΨ
  · have hA : 1024 * δ ^ 27 ≤ δ ^ 28 := by rw [hμ]; exact Nat.mul_le_mul_right _ hδ
    have hp : 0 < δ ^ 27 := by positivity
    unfold relInProof relInProof_6; linarith

end Main

end

end IsogenyEstimates.M.SumUnivThreeCoeffMkTheory
