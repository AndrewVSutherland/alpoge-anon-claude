module

public import P.EffectiveFunctionFields.PrimitiveElementModels.ValuationConditionArithmetic2
public import P.EffectiveFunctionFields.PrimitiveElementModels.AlgOfSizeOfDigitsFin
public import P.EffectiveFunctionFields.PrimitiveElementModels.ExpBound
public import P.EffectiveFunctionFields.PrimitiveElementModels.EncodeBound
public import P.EffectiveFunctionFields.PrimitiveElementModels.Bound

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic

open MvPolynomial Arithmetic.V.EffectiveForm Fintype Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_3

section denInProof_15
variable {ι α β : Type} [Fintype α] [Fintype β]

theorem formsIdentity_3 {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {m : ℕ} (ℓ : Fin m → β × α × α → ℤ)
    (ρ : ℕ) (θ : α → ι) (u : β → ι) (x : Option ι → S) (j : Fin m) :
    φ (formsImpl ℓ ρ θ u x j) = formsImpl ℓ ρ θ u (φ ∘ x) j := by
  simp [formsImpl, isHomogeneousEqEval_2, map_sum, map_mul, map_pow, map_intCast]

def mvPolynomialInProof_796 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) :
    Fin m → MvPolynomial (Option ι) ℤ :=
  formsImpl ℓ ρ θ u X

def mvPolynomialInProof_930 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) : Fin m → MvPolynomial ι ℤ :=
  formsImpl ℓ ρ θ u fun o => o.elim 1 X

def mvPolynomialInProof_396 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) (den : MvPolynomial ι ℤ)
    (Δ : MvPolynomial (Fin m) ℤ) : MvPolynomial ι ℤ :=
  den * aeval (mvPolynomialInProof_930 ℓ ρ θ u) Δ

def domainGtForm {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) (Y : MvPolynomial (Option ι) ℤ)
    (den : MvPolynomial ι ℤ) (P : Polynomial (MvPolynomial (Fin m) ℤ)) (d : ℕ) : MvPolynomial (Option ι) ℤ :=
  ∑ i ∈ Finset.range (d + 1), aeval (mvPolynomialInProof_796 ℓ ρ θ u) (P.coeff i) * Y ^ i * rename some den ^ (d - i)

theorem aevalEqForms_2 {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (f : Option ι → A) (j : Fin m) : aeval f (mvPolynomialInProof_796 ℓ ρ θ u j) = formsImpl ℓ ρ θ u f j := by
  have h := formsIdentity_3 (aeval (R := ℤ) f).toRingHom ℓ ρ θ u X j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [mvPolynomialInProof_796, h]
  congr 1
  funext o
  simp

theorem aevalIdentity_83 {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (Y : MvPolynomial (Option ι) ℤ) (den : MvPolynomial ι ℤ) (P : Polynomial (MvPolynomial (Fin m) ℤ))
    {d : ℕ} (hd : P.natDegree ≤ d) (f : Option ι → A) (eisensteinSeriesUpperHalfPlane : A)
    (hY : aeval f Y = aeval f (rename some den) * eisensteinSeriesUpperHalfPlane) :
    aeval f (domainGtForm ℓ ρ θ u Y den P d) =
      aeval f (rename some den) ^ d * P.eval₂ (aeval (formsImpl ℓ ρ θ u f)).toRingHom eisensteinSeriesUpperHalfPlane := by
  rw [domainGtForm, map_sum, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : aeval f (aeval (mvPolynomialInProof_796 ℓ ρ θ u) (P.coeff i)) = aeval (formsImpl ℓ ρ θ u f) (P.coeff i) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      show (fun j => aeval f (mvPolynomialInProof_796 ℓ ρ θ u j)) = formsImpl ℓ ρ θ u f from funext (aevalEqForms_2 ℓ ρ θ u f)]
  simp only [map_mul, map_pow, hc, hY, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hp : aeval f (rename some den) ^ d = aeval f (rename some den) ^ i * aeval f (rename some den) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [hp]
  ring

theorem aevalEqZero_158 {K L L' : Type} [Field K] [Field L] [Algebra K L] [CommRing L'] {w : ι → K} {T : L}
    (hT : Transcendental K T) {x : ι → L'} (hx : Specialises w x) {P : MvPolynomial (Option ι) ℤ}
    (hP : aeval (LiftCondition_3.encodeBound T w) P = 0) : aeval (fun o : Option ι => o.elim 1 x) P = 0 := by
  set Q := optionEquivLeft ℤ ι P with hQ
  have h1 : aeval (LiftCondition_3.encodeBound T w) P = Q.eval₂ (aeval (R := ℤ) fun i => algebraMap K L (w i)).toRingHom T :=
    EffectiveAlgebra.MinimalPrimTheory.aevalEqOptionEquivLeft_5 _ T P
  have hq : Polynomial.aeval T (Q.map (aeval (R := ℤ) w).toRingHom) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hP, h1]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  have hzeroImpl := (transcendental_iff.mp hT) _ hq
  have hc : ∀ k, aeval x (Q.coeff k) = 0 := fun k => hx _ (by
    have := congrArg (fun p => Polynomial.coeff p k) hzeroImpl
    simpa [Polynomial.coeff_map] using this)
  rw [EffectiveAlgebra.MinimalPrimTheory.aevalEqOptionEquivLeft_5, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by simp [← hQ, hc k]


theorem aevalIdentity_79 {σ A : Type} [CommRing A] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (z : σ → A) : aeval (fun j => a * z j) P = a ^ d * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {s ρ n : ℕ} {w : ι → K} {θ : α → ι}
  {u : β → ι} {T : L}

theorem aevalEqForms {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (x : ι → A) (j : Fin m) :
    aeval x (mvPolynomialInProof_930 ℓ ρ θ u j) = formsImpl ℓ ρ θ u (fun o : Option ι => o.elim 1 x) j := by
  have h := formsIdentity_3 (aeval (R := ℤ) x).toRingHom ℓ ρ θ u (fun o : Option ι => o.elim 1 X) j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [mvPolynomialInProof_930, h]
  congr 1
  funext o
  cases o <;> simp

theorem aevalIdentity_601 {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (den : MvPolynomial ι ℤ) (Δ : MvPolynomial (Fin m) ℤ) (x : ι → A) :
    aeval x (mvPolynomialInProof_396 ℓ ρ θ u den Δ) = aeval x den * aeval (formsImpl ℓ ρ θ u fun o : Option ι => o.elim 1 x) Δ := by
  rw [mvPolynomialInProof_396, map_mul, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
    show (fun j => aeval x (mvPolynomialInProof_930 ℓ ρ θ u j)) = formsImpl ℓ ρ θ u (fun o : Option ι => o.elim 1 x) from
      funext (aevalEqForms ℓ ρ θ u x)]

theorem algebraMapIdentity_89 (C : LiftCondition_3.Cone s ρ w θ u T n) (j : Fin (n + 2)) :
    formsEncodeBound C j = T * algebraMap K L (formsImpl C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) := by
  have h := formsIdentity_3 (algebraMap K L) C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
  rw [h, formsEncodeBound, formsImpl, formsImpl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [isHomogeneousEqEval_2, LiftCondition_3.encodeBound, Function.comp, Option.elim, map_one]
  ring

omit [CharZero L] in
theorem aevalEqAlgebraMap_41 (den : MvPolynomial ι ℤ) :
    aeval (LiftCondition_3.encodeBound T w) (rename some den) = algebraMap K L (aeval w den) := by
  rw [aeval_rename]
  exact aeval_algebraMap_apply L w den

theorem aevalNeZero_21 (C : LiftCondition_3.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) : aeval (formsEncodeBound C) Δ ≠ 0 := by
  have h : aeval (formsEncodeBound C) Δ = aeval (R := ℚ) (formsEncodeBound C) (map (Int.castRingHom ℚ) Δ) := by
    rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  rw [h]
  intro h0
  apply hΔ
  have h1 : map (Int.castRingHom ℚ) Δ = 0 := C.indep.eq_zero_of_aeval_eq_zero _ h0
  exact MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (by rw [h1, map_zero])

theorem aevalNeZero_70 (C : LiftCondition_3.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) (hh : Δ.IsHomogeneous Δ.totalDegree) : aeval w (mvPolynomialInProof_396 C.ℓ ρ θ u C.den Δ) ≠ 0 := by
  rw [aevalIdentity_601]
  refine mul_ne_zero C.ne_zero.2.2 fun h0 => aevalNeZero_21 C hΔ ?_
  rw [show formsEncodeBound C = fun j => T * algebraMap K L (formsImpl C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) from
    funext (algebraMapIdentity_89 C), aevalIdentity_79 hh,
    show (fun j => algebraMap K L (formsImpl C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j)) =
      algebraMap K L ∘ formsImpl C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) from rfl,
    aeval_algebraMap_apply, h0, map_zero, mul_zero]

theorem aevalNeEval_3 (hT : Transcendental K T) (C : LiftCondition_3.Cone s ρ w θ u T n)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (hnum : ∀ o, derivationInProof_2 C (num o) = aeval (formsEncodeBound C) Δ * LiftCondition_3.encodeBound T w o) (L' : Type) [Field L'] (x : ι → L')
    (hx : Specialises w x) (hoff : aeval x (mvPolynomialInProof_396 C.ℓ ρ θ u C.den Δ) ≠ 0) :
    ∃ (t : Fin (n + 2) → L') (y : L'), aeval t Δ ≠ 0 ∧ C.F.eval₂ (aeval t).toRingHom y = 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t Δ * o.elim 1 x := by
  set f : Option ι → L' := fun o => o.elim 1 x with hf
  rw [aevalIdentity_601] at hoff
  obtain ⟨hd0Impl, hValueNonneg_26⟩ := mul_ne_zero_iff.mp hoff
  have hdx : aeval f (rename some C.den) = aeval x C.den := by rw [aeval_rename]; rfl
  have hY : aeval f C.Y = aeval f (rename some C.den) * (aeval f C.Y / aeval x C.den) := by
    rw [hdx, mul_div_cancel₀ _ hd0Impl]
  have hAevalIdentity_19 : aeval (LiftCondition_3.encodeBound T w) C.Y = aeval (LiftCondition_3.encodeBound T w) (rename some C.den) * C.y := by
    rw [aevalEqAlgebraMap_41, C.residueNeEval.1]
  have hpowImpl : aeval f (rename some C.den) ^ C.F.natDegree ≠ 0 := by rw [hdx]; exact pow_ne_zero _ hd0Impl
  refine ⟨formsImpl C.ℓ ρ θ u f, aeval f C.Y / aeval x C.den, hValueNonneg_26, ?_, fun o => ?_⟩
  · have hL := aevalIdentity_83 C.ℓ ρ θ u C.Y C.den C.F le_rfl (LiftCondition_3.encodeBound T w) C.y hAevalIdentity_19
    have hF : derivationInProof_2 C C.F = 0 := (C.minimal C.F).mpr dvd_rfl
    rw [show C.F.eval₂ (aeval (formsImpl C.ℓ ρ θ u (LiftCondition_3.encodeBound T w))).toRingHom C.y = derivationInProof_2 C C.F from rfl, hF,
      mul_zero] at hL
    have h1 := aevalEqZero_158 hT hx hL
    rw [aevalIdentity_83 C.ℓ ρ θ u C.Y C.den C.F le_rfl f _ hY] at h1
    exact (mul_eq_zero.mp h1).resolve_left hpowImpl
  · set d := (num o).natDegree
    have hAevalIdentity_24 : ∀ g : Option ι → L', aeval g (aeval (mvPolynomialInProof_796 C.ℓ ρ θ u) Δ) = aeval (formsImpl C.ℓ ρ θ u g) Δ :=
      fun g => by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
          show (fun j => aeval g (mvPolynomialInProof_796 C.ℓ ρ θ u j)) = formsImpl C.ℓ ρ θ u g from funext (aevalEqForms_2 _ ρ θ u g)]
    have hBaseChangeEqAlgebraMap : aeval (LiftCondition_3.encodeBound T w) (aeval (mvPolynomialInProof_796 C.ℓ ρ θ u) Δ) = aeval (formsEncodeBound C) Δ := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
        show (fun j => aeval (LiftCondition_3.encodeBound T w) (mvPolynomialInProof_796 C.ℓ ρ θ u j)) = formsEncodeBound C from
          funext (aevalEqForms_2 _ ρ θ u (LiftCondition_3.encodeBound T w))]
    have hL : aeval (LiftCondition_3.encodeBound T w) (domainGtForm C.ℓ ρ θ u C.Y C.den (num o) d -
        aeval (mvPolynomialInProof_796 C.ℓ ρ θ u) Δ * X o * rename some C.den ^ d) = 0 := by
      rw [map_sub, aevalIdentity_83 C.ℓ ρ θ u C.Y C.den (num o) le_rfl (LiftCondition_3.encodeBound T w) C.y hAevalIdentity_19,
        show (num o).eval₂ (aeval (formsImpl C.ℓ ρ θ u (LiftCondition_3.encodeBound T w))).toRingHom C.y = derivationInProof_2 C (num o) from rfl,
        hnum o, map_mul, map_mul, map_pow, hBaseChangeEqAlgebraMap, aeval_X]
      ring
    have h1 := aevalEqZero_158 hT hx hL
    rw [map_sub, aevalIdentity_83 C.ℓ ρ θ u C.Y C.den (num o) le_rfl f _ hY, map_mul, map_mul, map_pow,
      hAevalIdentity_24, aeval_X, sub_eq_zero] at h1
    have hp : aeval f (rename some C.den) ^ d ≠ 0 := by rw [hdx]; exact pow_ne_zero _ hd0Impl
    have h2 : aeval f (rename some C.den) ^ d * (num o).eval₂ (aeval (formsImpl C.ℓ ρ θ u f)).toRingHom
        (aeval f C.Y / aeval x C.den) = aeval f (rename some C.den) ^ d * (aeval (formsImpl C.ℓ ρ θ u f) Δ * f o) := by
      rw [h1]; ring
    exact mul_left_cancel₀ hp h2

end denInProof_15


section MvPowerSeriesCondition
open EffectiveAlgebra.MinimalPrimTheory

theorem boundedDegree_29 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : NatDegreeBoundedDegreeCondition g q) : NatDegreeBoundedDegreeCondition g' q :=
  ⟨hq.1.trans h, fun k => boundedDegree_8 h (hq.2 k)⟩

theorem polynomialInProof_31 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hP : Bounded g P) (hq : NatDegreeBoundedDegreeCondition g' q) : NatDegreeBoundedDegreeCondition (g + g') (Polynomial.C P * q) :=
  ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hq.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [Polynomial.coeff_C_mul]; exact boundedDegree_3 hP (hq.2 k)⟩

theorem boundedDegreeGtElim {ι : Type} (o : Option ι) :
    Bounded 1 ((fun o : Option ι => o.elim (1 : MvPolynomial ι ℤ) X) o) := by
  cases o with
  | none => exact (by simpa using (boundedDegreeMvPolynomial_4 (σ := ι) (g := 1) 1 (by norm_num)))
  | some i => exact boundedDegreeMvPolynomial i

theorem boundedDegreeUniv {ι α β : Type} [Fintype α] [Fintype β] {m s : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ)
    (θ : α → ι) (u : β → ι) (hℓ : ∀ j q, (ℓ j q).natAbs ≤ s) (j : Fin m) :
    Bounded (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card) (mvPolynomialInProof_930 ℓ ρ θ u j) := by
  have htermImpl : ∀ q ∈ (Finset.univ : Finset (β × α × α)), Bounded (s + (1 + 1 + ρ * 1 + 1))
      (((ℓ j q : ℤ) : MvPolynomial ι ℤ) * isHomogeneousEqEval_2 ρ θ u (fun o : Option ι => o.elim 1 X) q) := fun q _ => by
    have hC : Bounded s (((ℓ j q : ℤ) : MvPolynomial ι ℤ)) := by
      have := boundedDegreeMvPolynomial_4 (σ := ι) (ℓ j q) ((hℓ j q).trans (Nat.lt_two_pow_self).le)
      simpa using this
    exact boundedDegree_3 hC (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegreeGtElim none)
      (boundedDegreeGtElim _)) (boundedDegree_4 (boundedDegreeGtElim _) ρ)) (boundedDegreeGtElim _))
  exact ((boundedDegree_2 ι (β × α × α) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ htermImpl).1

theorem hcardEqn (hW : ValuationSubringNeZeroUnitGermData) (hI : ValuationConditionArithmetic_2) (hL : RedData) (hV : ValuationConditionArithmetic_4) : ValuationConditionArithmetic := by
  intro G hG hT E s ρ n ι α β γ L _ _ _ _ _ _ w θ u v X hw hcard hu hvImpl hX C
  obtain ⟨D₁, N, rangeEqTop, eqn, base, product, rel, hSizeEqBy, hPowBound_73, hh₁, hsep, hConeMemRange, hbase, hprodImpl, oneLeExpExp, hrel, hclosed⟩ :=
    hI hW G hG hT E s ρ n ι α β L w θ u X hw hcard hX C
  obtain ⟨D₂, num, hb₂, hnb, hPowBound_75, hh₂, hAddBound_20, hnum⟩ := hL hW G hG hT E s ρ n ι α β L w θ u X hw hcard hX C
  obtain ⟨i, hi⟩ : ∃ i, w (u i) ≠ 0 := by
    by_contra h; exact hu (funext fun i => not_not.mp fun hNeInProof => h ⟨i, hNeInProof⟩)
  obtain ⟨j, hj⟩ : ∃ j, w (v j) ≠ 0 := by
    by_contra h; exact hvImpl (funext fun j => not_not.mp fun hNeInProof => h ⟨j, hNeInProof⟩)
  obtain ⟨D₃, p, hMulIdentity_15, hpb, hValueNonnegIdentity, hAevalEqMemInsertSelf, hp⟩ := hV hW G hG hT E s (G^[2000] s) ρ n ι α β L w θ u X hw hcard
    (hG.bLePow _ _) hX C D₂ num hb₂ hnb hPowBound_75 hh₂ hAddBound_20 hnum (u i) (v j) hi hj
  have hle : ∀ {a b : ℕ}, a ≤ b → G^[a] s ≤ G^[b] s := fun h => hG.powLeSize h le_rfl
  have hs2Impl : G^[2000] (G^[2000] s) = G^[4000] s := by rw [← Function.iterate_add_apply]
  rw [hs2Impl] at hMulIdentity_15 hpb
  have hS : ∀ {x : ℕ}, x ≤ G^[4007] s → x ≤ G^[99 ^ 2] s := fun h => hG.up h (by norm_num)
  have hsB : s ≤ G^[4000] s := hG.bLePow _ _
  have hBBound_9 : ρ ≤ G^[4000] s := le_trans (by omega) hsB
  have realInProof_99 : card α ≤ G^[4000] s := le_trans (by omega) hsB
  have expInProof_153 : card β ≤ G^[4000] s := le_trans (by omega) hsB
  have h3 : 3 ≤ G^[4001] s := le_trans (by norm_num) ((hG.powBoundInProof_7 s).trans (hle (by norm_num)))
  have h1B : G^[2000] s ≤ G^[4000] s := hle (by norm_num)
  have hs1 : G^[2000] s ≤ G^[4007] s := hle (by norm_num)
  have h2B : G^[2000] s + G^[4000] s + G^[2000] s ≤ G^[4002] s :=
    hG.add_memInProof (hG.up (hG.add_memInProof h1B le_rfl) le_rfl) (hG.up h1B (by norm_num))
  have boundedDegree_143 : G^[2000] s + G^[2000] s + G^[4000] s ≤ G^[4002] s :=
    hG.add_memInProof (hG.up (hG.add_memInProof h1B h1B) le_rfl) (hG.up le_rfl (by norm_num))
  have hc : (Finset.univ : Finset (β × α × α)).card ≤ G^[4002] s := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
    exact hG.mulLeMax (hG.up expInProof_153 (by norm_num)) (hG.mulLeMax realInProof_99 realInProof_99)
  have constantHImpl : s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card ≤ G^[4003] s := by
    have e : s + ρ + 3 ≤ G^[4002] s := hG.add_memInProof (hG.add_memInProof hsB hBBound_9) h3
    have e' : s + (1 + 1 + ρ * 1 + 1) ≤ G^[4002] s := by omega
    exact hG.add_memInProof e' hc
  set Δ := D₁ * D₂ * D₃ with hΔ
  set t := formsEncodeBound C with ht
  have hValueNonneg_26 : Δ ≠ 0 := mul_ne_zero (mul_ne_zero hPowBound_73 hPowBound_75) hValueNonnegIdentity
  have hdegImpl : Δ.totalDegree = D₁.totalDegree + D₂.totalDegree + D₃.totalDegree :=
    ((hh₁.mul hh₂).mul hAevalEqMemInsertSelf).totalDegree hValueNonneg_26
  have hIsHomogeneousIdentity_3 : Δ.IsHomogeneous Δ.totalDegree := by rw [hdegImpl]; exact (hh₁.mul hh₂).mul hAevalEqMemInsertSelf
  have ht₁ : aeval t D₁ ≠ 0 := aevalNeZero_21 C hPowBound_73
  have ht₂ : aeval t D₂ ≠ 0 := aevalNeZero_21 C hPowBound_75
  have ht₃ : aeval t D₃ ≠ 0 := aevalNeZero_21 C hValueNonnegIdentity
  have hvalImpl : ∀ k, (Polynomial.C (D₂ * D₃) * rangeEqTop k).eval₂ (aeval t).toRingHom C.y / aeval t Δ =
      derivationInProof_2 C (rangeEqTop k) / aeval t D₁ := fun k => by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change aeval t (D₂ * D₃) * derivationInProof_2 C (rangeEqTop k) / aeval t (D₁ * D₂ * D₃) = _
    simp only [map_mul]
    field_simp
  have hDerivationEqAeval : ∀ o, derivationInProof_2 C (Polynomial.C (D₁ * D₃) * num o) = aeval t Δ * LiftCondition_3.encodeBound X w o := fun o => by
    change (Polynomial.C (D₁ * D₃) * num o).eval₂ (aeval t).toRingHom C.y = _
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change aeval t (D₁ * D₃) * derivationInProof_2 C (num o) = _
    rw [hnum o]
    simp only [hΔ, map_mul]
    ring
  have hBoundedDegree : Bounded (s + ((G^[2000] s + G^[2000] s + G^[4000] s) + (G^[2000] s + G^[2000] s + G^[4000] s) *
      (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card))) (mvPolynomialInProof_396 C.ℓ ρ θ u C.den Δ) :=
    boundedDegree_3 C.size.2.2.2.2 ((boundedDegree_2 (Fin (n + 2)) ι _ _ Δ Δ).2.2.2.2.2.2.2.2.2.2.2.1
      (boundedDegree_3 (boundedDegree_3 hSizeEqBy.1 hb₂) hMulIdentity_15) _ (boundedDegreeUniv C.ℓ ρ θ u C.size.2.2.1))
  have hDen : s + ((G^[2000] s + G^[2000] s + G^[4000] s) + (G^[2000] s + G^[2000] s + G^[4000] s) *
      (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card)) ≤ G^[4007] s := by
    have e1 := hG.mulLeMax (hG.up boundedDegree_143 (by norm_num)) constantHImpl
    have e2 := hG.add_memInProof (hG.up boundedDegree_143 (by norm_num)) e1
    have e3Impl := hG.add_memInProof (hG.up hsB (by norm_num)) e2
    exact hG.up e3Impl (by norm_num)
  refine ⟨⟨C.wt, C.F, Δ, fun o => Polynomial.C (D₁ * D₃) * num o, C.ℓ, C.lead, N,
    fun k => Polynomial.C (D₂ * D₃) * rangeEqTop k, eqn, base, product, rel, mvPolynomialInProof_396 C.ℓ ρ θ u C.den Δ, C.y,
    ?_, ⟨C.ne_zero.1, C.ne_zero.2.1, hValueNonneg_26, aevalNeZero_70 C hValueNonneg_26 hIsHomogeneousIdentity_3⟩, ⟨C.monic, hConeMemRange⟩, ?_, ?_, C.indep,
    C.minimal, hDerivationEqAeval, ?_, ?_, ?_, ?_, ?_, fun L' _ x hx hoff => aevalNeEval_3 hX C Δ _ hDerivationEqAeval L' x hx hoff⟩⟩
  · have hsS : s ≤ G^[99 ^ 2] s := hG.bLePow _ _
    refine ⟨C.size.1.trans hsS, boundedDegree_29 hsS C.size.2.1,
      boundedDegree_8 (hS (boundedDegree_143.trans (hle (by norm_num)))) (boundedDegree_3 (boundedDegree_3 hSizeEqBy.1 hb₂) hMulIdentity_15),
      fun o => boundedDegree_29 (hS (h2B.trans (hle (by norm_num))))
        (polynomialInProof_31 (boundedDegree_3 hSizeEqBy.1 hMulIdentity_15) (hnb o)),
      fun j q => (C.size.2.2.1 j q).trans hsS,
      boundedDegree_8 (hS hDen) hBoundedDegree, hSizeEqBy.2.1.trans (hS hs1),
      fun k => ⟨boundedDegree_29 (hS (h2B.trans (hle (by norm_num))))
        (polynomialInProof_31 (boundedDegree_3 hb₂ hMulIdentity_15) (hSizeEqBy.2.2.1 k).1),
        boundedDegree_29 (hS hs1) (hSizeEqBy.2.2.1 k).2⟩,
      fun k => boundedDegree_8 (hS hs1) (hSizeEqBy.2.2.2.1 k), fun k hk => hSizeEqBy.2.2.2.2 k (le_trans (hS hs1) hk)⟩
  · refine ⟨hIsHomogeneousIdentity_3, C.homogeneous, fun o k => ?_⟩
    simp only [Polynomial.coeff_C_mul]
    rcases hAddBound_20 o k with h | ⟨d, hd, hNatDegreeEqPolynomial⟩
    · left; rw [h, mul_zero]
    · right
      refine ⟨D₁.totalDegree + D₃.totalDegree + d, ?_, (hh₁.mul hAevalEqMemInsertSelf).mul hNatDegreeEqPolynomial⟩
      rw [hdegImpl]
      generalize k * C.wt = a at hd ⊢
      omega
  · change Polynomial.C (D₁ * D₂ * D₃) ∈ _
    rw [mul_assoc, Polynomial.C_mul]
    exact Ideal.mul_mem_right _ _ hsep
  · refine ⟨i, j, Polynomial.C (D₁ * D₂) * p, 1, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, pow_one]
    change aeval t (D₁ * D₂) * derivationInProof_2 C p * _ = aeval t (D₁ * D₂ * D₃)
    rw [mul_assoc, hp, map_mul (aeval t) (D₁ * D₂) D₃]
  · refine ⟨fun k => ?_, fun q => ?_⟩
    · change (Polynomial.C (D₂ * D₃) * rangeEqTop (base k)).eval₂ (aeval t).toRingHom C.y = aeval t Δ * t k
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change aeval t (D₂ * D₃) * derivationInProof_2 C (rangeEqTop (base k)) = _
      rw [hbase k]
      simp only [hΔ, map_mul]
      ring
    · change (Polynomial.C (D₂ * D₃) * rangeEqTop (product q)).eval₂ (aeval t).toRingHom C.y = aeval t Δ * _
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change aeval t (D₂ * D₃) * derivationInProof_2 C (rangeEqTop (product q)) = _
      rw [hprodImpl q]
      simp only [hΔ, map_mul]
      ring
  · intro k
    have h := oneLeExpExp k
    rw [← hvalImpl k] at h
    exact h
  · have h := hrel
    rw [← funext hvalImpl] at h
    exact h
  · have h := hclosed
    rw [← funext hvalImpl] at h
    exact h

end MvPowerSeriesCondition

end Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic
