import P.NumberFieldAbc.UniformEffectiveAlgebra.Point
import P.NumberFieldAbc.UniformEffectiveAlgebra.SupportCoeff

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.WittTaylorExpansion Arithmetic.V.MvPolynomialPolynomialRootClsData
  Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst CharZeroPointCondition)
open Arithmetic.V.EffectiveLogDerivatives (SubmonoidEtaleCoordinatesIsOpenData)
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Fintype (card)

namespace TrailingCoeffNonzeroIffNonzeroTheory

section Point
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

theorem evalIdentity_13 (y : z.A) : z.val y = z.φ y := by
  simp [PointImpl.val]

theorem valueEqZero_2 : z.val 0 = 0 := by
  simpa using evalIdentity_13 z 0

theorem algebraMapInProof_2 {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') =
    z.val y * z.val y' := by
  have h := evalIdentity_13 z (⟨y, hy⟩ * ⟨y', hy'⟩)
  rw [map_mul, ← evalIdentity_13, ← evalIdentity_13] at h
  exact h

variable [Algebra F K] (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)

def polynomialMvPolynomial_19 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    MvPolynomial (γ ⊕ σ) ℤ →+* z.A :=
  eval₂Hom (Int.castRingHom z.A) (Sum.elim (fun k => ⟨algebraMap F K (c k), (hF _).1⟩) fun i =>
      ⟨u i, hu i⟩)

def mvPolynomialInProof_443 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial σ F →+* z.A :=
  eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hF f).1) fun i => ⟨u i, hu i⟩

include hF

theorem subtypeEqDerivation {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (polynomialMvPolynomial_19 z hF c u hu) = derivationInProof_2 (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [polynomialMvPolynomial_19, derivationInProof_2]
  · rintro (k | i) <;> simp [polynomialMvPolynomial_19, derivationInProof_2]

theorem derivationIdentity_33 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (polynomialMvPolynomial_19 z hF c u hu) = derivationInProof_2 c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [polynomialMvPolynomial_19, derivationInProof_2]
  · rintro (k | i)
    · simp only [polynomialMvPolynomial_19, RingHom.comp_apply, derivationInProof_2, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← evalIdentity_13]
      exact (hF _).2
    · simp only [polynomialMvPolynomial_19, RingHom.comp_apply, derivationInProof_2, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
          Function.comp_apply]
      rw [← evalIdentity_13]

theorem subtypeEqAeval_2 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (mvPolynomialInProof_443 z hF u hu) = (aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f; simp [mvPolynomialInProof_443]
  · intro i; simp [mvPolynomialInProof_443]

theorem mvPolynomialEqAeval_16 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (mvPolynomialInProof_443 z hF u hu) = (aeval (z.val ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp only [mvPolynomialInProof_443, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← evalIdentity_13]
    exact (hF f).2
  · intro i
    simp only [mvPolynomialInProof_443, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_X, Function.comp_apply]
    rw [← evalIdentity_13]

theorem derivationIdentity_31 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    derivationInProof_2 (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (derivationInProof_2 (algebraMap F K ∘ c) u P) =
        derivationInProof_2 c (z.val ∘ u) P := by
  have e1 : derivationInProof_2 (algebraMap F K ∘ c) u P = (polynomialMvPolynomial_19 z hF c u hu P : K) :=
    (RingHom.congr_fun (subtypeEqDerivation z hF c u hu) P).symm
  refine ⟨e1 ▸ (polynomialMvPolynomial_19 z hF c u hu P).2, ?_⟩
  rw [e1, evalIdentity_13, ← RingHom.comp_apply, derivationIdentity_33 z hF c u hu]

theorem algebraMapIdentity_111 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    evalDerivation (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (evalDerivation (algebraMap F K ∘ c) u Θ q) = evalDerivation c (z.val ∘ u) (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (polynomialMvPolynomial_19 z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (derivationInProof_2 (algebraMap F K ∘ c) u) Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← subtypeEqDerivation z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (derivationInProof_2 c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← derivationIdentity_33 z hF c u hu]
    · simp [ψ, evalIdentity_13 z ⟨Θ, hΘ⟩]
  have e1 : evalDerivation (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1 q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, evalIdentity_13, ← RingHom.comp_apply, h2]
  rfl

theorem evalIdentity_87 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val y) := by
  let ψ := Polynomial.eval₂RingHom (mvPolynomialInProof_443 z hF u hu) ⟨y, hy⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (aeval u).toRingHom y := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (subtypeEqAeval_2 z hF u hu) p
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (aeval (z.val ∘ u)).toRingHom (z.val y) := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (mvPolynomialEqAeval_16 z hF u hu) p
    · simp [ψ, evalIdentity_13 z ⟨y, hy⟩]
  have e1 : R.eval₂ (aeval u).toRingHom y = (ψ R : K) := (RingHom.congr_fun h1 R).symm
  refine ⟨e1 ▸ (ψ R).2, ?_⟩
  rw [e1, evalIdentity_13, ← RingHom.comp_apply, h2]
  rfl

end Point

section cardinalInProof_3
variable {γ σ F : Type} [Field F]

theorem derivationEqAeval {S : Type} [CommRing S] (c : γ → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    derivationInProof_2 c x P = aeval (Sum.elim c x) P := by
  rw [derivationInProof_2, aeval_def, algebraMap_int_eq]
  rfl

theorem derivationIdentity_22 {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : derivationInProof_2 c x (rename (Sum.map j id) P) = derivationInProof_2 (c ∘ j) x P := by
  rw [derivationEqAeval, derivationEqAeval, aeval_rename, Sum.elim_comp_map]
  rfl

theorem aevalIdentity_15 {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = derivationInProof_2 (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [subst, derivationInProof_2]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [derivationInProof_2]

theorem aevalEqDerivation_4 (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = derivationInProof_2 c u P :=
  aevalIdentity_15 c u P

theorem algebraMapEqMvPolynomial {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K) (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem pderivMapMvPolynomialGt {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : AevalPderivCondition T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x) :
        AevalPderivCondition T (fun i => subst c (ρ i)) x := by
  simpa only [AevalPderivCondition, algebraMapEqMvPolynomial, pderiv_map, MvPolynomial.aeval_map_algebraMap] using h

end cardinalInProof_3

section relationInProof_2
variable {γ ι F : Type} [Field F] {s : ℕ} (e : Fin s ↪ ι)

def index (t : Finset.univ.map e) : Fin s := (Finset.mem_map.1 t.2).choose

theorem indexEqT (t : Finset.univ.map e) : e (index e t) = t := (Finset.mem_map.1 t.2).choose_spec.2

def zMod_8 : γ ⊕ Option (Finset.univ.map e) → Option (γ ⊕ Fin s) :=
  Sum.elim (fun k => some (.inl k)) fun o => o.elim none fun t => some (.inr (index e t))

def mvPolynomialToSumCoordinateRing {σ : Type} (c : γ → F) : MvPolynomial (γ ⊕ σ) ℤ →+* MvPolynomial σ F :=
  (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom

def polynomialMvPolynomial_13 (c : γ → F) (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) :
    Polynomial (MvPolynomial (Fin s) F) :=
  (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (zMod_8 e) P)).map (mvPolynomialToSumCoordinateRing c)

theorem aevalEqEval_24 {L : Type} [CommRing L] [Algebra F L] (c : γ → F)
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (y : L) (w : Fin s → L) :
    aeval (fun o => o.elim y fun t => w (index e t)) (subst c P) =
        (polynomialMvPolynomial_13 e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, polynomialMvPolynomial_13, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [subst, map_add, Polynomial.map_add, Polynomial.eval₂_add, polynomialMvPolynomial_13] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, polynomialMvPolynomial_13] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [zMod_8, mvPolynomialToSumCoordinateRing, optionEquivLeft_X_some]
    · simp [zMod_8, mvPolynomialToSumCoordinateRing, optionEquivLeft_X_none]
    · simp [zMod_8, mvPolynomialToSumCoordinateRing, optionEquivLeft_X_some]

end relationInProof_2

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem arithmeticOne {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : MvPolynomialAevalCondition_2 d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : MvPolynomialAevalCondition_2 d' r' t :=
  let ⟨H, h0, hdegImpl, hc, hvImpl⟩ := h
  ⟨H, h0, hdegImpl.trans hd, fun α => (hc α).trans hr, hvImpl⟩

theorem filterUniv (relation : NumberFieldMvPolynomialCondition_13) (z : PointImpl K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : Bounded g P) (hP0 : subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval (fun o => o.elim y fun t => x' t) (subst c P) = 0) :
    MvPolynomialAevalCondition_2 g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
  classical
  set filterInProof := polynomialMvPolynomial_13 e c P with hPf
  have hw : (fun o : Option (Finset.univ.map e) => o.elim y fun t => (x' ∘ e) (index e t)) =
      fun o => o.elim y fun t => x' t := by
    funext o
    cases o with
    | none => rfl
    | some t => simp [indexEqT]
  have hgen : filterInProof.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hPf, ← aevalEqEval_24, hw]
    exact hrel
  have hNeInProof : filterInProof ≠ 0 := by
    intro h0
    apply hP0
    have h1 := aevalEqEval_24 e c P (L := MvPolynomial (Option (Finset.univ.map e)) F)
        (X none)
      (fun i => X (some ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩))
    have hX : (fun o : Option (Finset.univ.map e) => o.elim (X none) fun t =>
        (X (some ⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩) :
          MvPolynomial (Option (Finset.univ.map e)) F)) = X := by
      funext o
      cases o with
      | none => rfl
      | some t =>
        have ht : (⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩ :
            Finset.univ.map e) = t :=
          Subtype.ext (indexEqT e t)
        simp only [Option.elim_some, ht]
    rw [hX, aeval_X_left_apply] at h1
    rw [h1, ← hPf, h0, Polynomial.eval₂_zero]
  set k := filterInProof.natTrailingDegree with hk
  obtain ⟨R, hR⟩ : Polynomial.X ^ k ∣ filterInProof :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hk0Impl : filterInProof.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hNeInProof
  have hR0Impl : R.coeff 0 = filterInProof.coeff k := by
    have h := Polynomial.coeff_X_pow_mul R k 0
    rw [zero_add] at h
    rw [hR, h]
  have hEvalIdentity_29 : R.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hgen
    exact (mul_eq_zero.mp hgen).resolve_left (pow_ne_zero _ hy0)
  obtain ⟨-, hvalImpl⟩ := evalIdentity_87 z hF (x' ∘ e) (fun i => (hx _).1) hy R
  have hxe : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  rw [hEvalIdentity_29, valueEqZero_2, hxe, hyv, Polynomial.eval₂_at_zero, hR0Impl] at hvalImpl
  set q := (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (zMod_8 e) P)).coeff k
  have hq : filterInProof.coeff k = subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((optionEquivLeftInProof (boundedDegreeRename hP _)).2
      k) ?_ ?_
  · rw [← hq]
    exact hk0Impl
  · rw [← hq]
    simpa using hvalImpl.symm

end Relation

section Bounds
variable {a : ℕ} {G : ℕ → ℕ}

theorem powBoundInProof_279 (hG : MonotoneCondition a G) (b : ℕ) : (a + b + 2) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticInProof
  exact Nat.pow_le_pow_right (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem addBound_9 (hG : MonotoneCondition a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by norm_num) _) (powBoundInProof_279 hG b)

theorem bLePow (hG : MonotoneCondition a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((addBound_9 hG _).trans' (by omega))

theorem powBoundInProof_6 (hG : MonotoneCondition a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  refine (Monotone.iterate hG.1 i hb).trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact Monotone.iterate hG.1 i (bLePow hG d b')

theorem addBound_178 (hG : MonotoneCondition a G) {A B M : ℕ} (hA : A ≤ M + 1) (hB : B ≤ M) : A * (1 + B * B) ≤
    G M := by
  refine le_trans ?_ (powBoundInProof_279 hG M)
  have h1 : A * (1 + B * B) ≤ (M + 1) * (1 + M * M) := Nat.mul_le_mul hA (by nlinarith)
  refine h1.trans (le_trans ?_ (Nat.pow_le_pow_left (by omega : M + 2 ≤ a + M + 2) 3))
  ring_nf
  nlinarith

theorem addBound_102 {A B M : ℕ} {S C Y : ℝ} (hS : 0 ≤ S) (hY : 0 ≤ Y) (hC : C ≤ B * (B * (1 + S)))
    (hM : A * (1 + B * B) ≤ M) : A * (1 + C + Y) ≤ M * (1 + S + Y) := by
  have hM' : (A : ℝ) * (1 + B * B) ≤ M := by exact_mod_cast hM
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h0 : 0 ≤ (A : ℝ) * (S + B * B * Y) := by positivity
  calc (A : ℝ) * (1 + C + Y) ≤ A * (1 + B * (B * (1 + S)) + Y) := by gcongr
    _ ≤ A * (1 + B * B) * (1 + S + Y) := by nlinarith
    _ ≤ M * (1 + S + Y) := mul_le_mul_of_nonneg_right hM' (by positivity)

end Bounds

section Model
variable {F : Type} [Field F]

theorem boundedDegree_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : NatDegreeBoundedDegreeCondition g q) : NatDegreeBoundedDegreeCondition g' q :=
  ⟨hq.1.trans h, fun k => boundedDegree h (hq.2 k)⟩

theorem isAdmissibleInProof_4 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : ModelInProof γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (hvImpl : IsAdmissibleImpl g 𝓜 I) : IsAdmissibleImpl g' 𝓜 I :=
  ⟨hvImpl.1, hvImpl.2.1, hvImpl.2.2.1.trans h, boundedDegree h hvImpl.2.2.2.1, boundedDegree_7 h hvImpl.2.2.2.2.1,
    fun f => boundedDegree_7 h (hvImpl.2.2.2.2.2.1 f), fun β => boundedDegree h (hvImpl.2.2.2.2.2.2 β)⟩

theorem valueNonneg_54 [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem quotOfSizeElim {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : Bounded N θ) (hOneIdentity_13 : NatDegreeBoundedDegreeCondition N el) (hdl : Bounded N dl) {v : F}
    (hD : derivationInProof_2 c (x ∘ e) dl ≠ 0)
    (hvImpl : derivationInProof_2 c (x ∘ e) dl * v = evalDerivation c (x ∘ e) (derivationInProof_2 c x θ) el) :
    QuotOfSize ((N + 1) ^ 2) (Sum.elim c x) v := by
  have hAevalIdentity_4 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = derivationInProof_2 c (x ∘ e) P := by
    intro P
    rw [aeval_rename, derivationEqAeval, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      derivationInProof_2 c (x ∘ e) :=
    RingHom.ext fun P => by simpa using hAevalIdentity_4 P
  have hdegImpl := hOneIdentity_13.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine boundedDegree ?_ (boundedDegreeMembership_2 _ _ fun i hi =>
      boundedDegree (?_ : N + i * N ≤ N + N * N)
          (boundedDegree_3 (boundedDegreeRename (hOneIdentity_13.2 i) _) (boundedDegree_4 hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact boundedDegree (by nlinarith) (boundedDegreeRename hdl _)
  · rw [hAevalIdentity_4]
    exact hD
  · rw [hAevalIdentity_4, hvImpl]
    unfold evalDerivation
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← derivationEqAeval]

end Model

end TrailingCoeffNonzeroIffNonzeroTheory

end Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra

namespace Arithmetic.V.GrowthSteps
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.WittTaylorExpansion Arithmetic.V.MvPolynomialPolynomialRootClsData
  Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst CharZeroPointCondition)
open Fintype (card)

theorem hliftHcover (specIdentity : NumberFieldMvPolynomialCondition_25) (relation : NumberFieldMvPolynomialCondition_13)
    (model : MonotoneConditionCondition_2) :
    ArithmeticCondition_21 := by
  intro hlift transcendentalAlgebraMap_9 hcover a G G' hstepImpl hquot hetale hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι hliftHcover_2 hρ
    het hx0 hnd
  obtain ⟨hcastInProof, h9Impl⟩ := hstepImpl
  obtain ⟨K, _, _, x', z, hloc, hF, hx, hEmptyGtFinrank, hind⟩ := specIdentity hlift F γ ι s c e ρ x het
  have hRelation := pderivMapMvPolynomialGt _ c ρ x' hEmptyGtFinrank
  obtain ⟨γ', _, c', j, θ, W, B, A, hAddBound_21, hθ, hW, hB, hA, hmonImpl, hrestImpl⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ hRelation hind
  dsimp only at hrestImpl
  obtain ⟨hEvalDerivationEqZero, hminImpl, hHrest, hBA⟩ := hrestImpl
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have hRelation_2 : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, derivationInProof_2 (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (derivationInProof_2 (algebraMap F K ∘ c) x' P) = derivationInProof_2 c x P := by
    intro P
    have h := derivationIdentity_31 z hF c x' hxA P
    rwa [hvx] at h
  have hAevalIdentity_4 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      derivationInProof_2 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          derivationInProof_2 (algebraMap F K ∘ c) x' P := by
    intro P
    rw [derivationIdentity_22, Function.comp_assoc, hAddBound_21.1]
  have hNeInProof : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, derivationInProof_2 c x P ≠ 0 →
      derivationInProof_2 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [hAevalIdentity_4] at h0
    apply hP
    rw [← (hspec P).2, h0, valueEqZero_2]
  have hMulNeZeroDistinct : ∀ l, x' l ≠ 0 := fun l h0 => hx0 l (by rw [← (hx l).2, h0, valueEqZero_2])
  set g₁ := G g + a + g with hg₁
  have hFInProof := addBound_9 hcastInProof g
  have hHmonoIdentity : g₁ ≤ G^[2] g := by
    have h := powBoundInProof_279 hcastInProof (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := hAddBound_21.2.1
    omega
  obtain ⟨Φ, _, 𝓜, matrixVandermondeEq, co, sym, hSymHuniv_2, -, hptImpl, hSymHuniv, huniv⟩ :=
      model transcendentalAlgebraMap_9 hcover a G hcastInProof hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (boundedDegree (by omega) hθ) (boundedDegree_7 (by omega) hW) (boundedDegree_7 (by omega) hB)
    (fun l => boundedDegree_7 (by omega) (hA l)) hmonImpl hind hMulNeZeroDistinct
    (fun f => ⟨boundedDegree (by omega) (boundedDegreeRename (hnd f).1 _),
      boundedDegree (by omega) (boundedDegreeRename (hnd f).2.1 _), hNeInProof _ (hnd f).2.2.1,
          hNeInProof _ (hnd f).2.2.2⟩)
    hEvalDerivationEqZero hminImpl hHrest hBA
  set N := G^[4] g₁ with hN
  have hPowEqLeTrans_9 : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact powBoundInProof_6 hcastInProof le_rfl hHmonoIdentity
  have hitImpl : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (powBoundInProof_6 hcastInProof hi le_rfl).trans (h9Impl g)
  have encodeInProof_9 : G g ≤ N := by
    have h := powBoundInProof_6 hcastInProof (i := 1) (j := 4) (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have coefficientNormInProof_5 : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact hitImpl 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => valueNonneg_54 (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => hAddBound_21.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hAddBound_21.2.1) (by positivity)
  by_cases hDl : derivationInProof_2 c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply hptImpl.1.ne_zero
      rw [← aevalIdentity_15, h0, map_zero]
    have hvan : aeval (x ∘ e) (subst c' 𝓜.dl) = 0 := by
      rw [aevalEqDerivation_4]
      exact hDl
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) hSymHuniv_2.2.2.2.1 hsub hvan
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (addBound_178 hcastInProof (by omega) (encodeInProof_9.trans hPowEqLeTrans_9)).trans coefficientNormInProof_5
    refine arithmeticOne hrel (hPowEqLeTrans_9.trans (hitImpl 6 (by omega))) ?_
    have := addBound_102 (Y := 0) hS le_rfl hC hM
    simpa using this
  have hPowEqHmono : G g ≤ G' g := by
    have h := hitImpl 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases hBoundedDegreeIdentity_9 : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded g h ∧ derivationInProof_2 c x h = 0 ∧
      derivationInProof_2 (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, listHeightLog, hh'⟩ := hBoundedDegreeIdentity_9
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, hMvPolynomialIdentity_21⟩ := hetale g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh hRelation
    rw [aevalIdentity_15 c x' h] at hMvPolynomialIdentity_21
    have hrel := filterUniv relation z hF e c P hP hP0 x' x hx (hspec h).1 hh'
      (by rw [(hspec h).2, listHeightLog]) hMvPolynomialIdentity_21
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := addBound_9 hcastInProof (G g); omega)
      (hitImpl 2 (by omega))
    refine arithmeticOne hrel hPowEqHmono (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at hBoundedDegreeIdentity_9
    obtain ⟨hDmem, hAevalIdentity_31⟩ := derivationIdentity_31 z hF c' (x' ∘ e) (fun i => hxA _) 𝓜.dl
    rw [hRelation_2] at hAevalIdentity_31
    obtain ⟨hRingKrullDim, hDerivationIdentity_21⟩ := derivationIdentity_31 z hF c' x' hxA θ
    rw [hvx] at hDerivationIdentity_21
    have hValuationIdentity_4 : ∀ f, matrixVandermondeEq f ∈ z.A ∧
        derivationInProof_2 c' (x ∘ e) 𝓜.dl * z.val (matrixVandermondeEq f) = evalDerivation c' (x ∘ e) (derivationInProof_2 c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨hEmem, hEval⟩ := algebraMapIdentity_111 z hF c' (x' ∘ e) (fun i => hxA _) hRingKrullDim (𝓜.el f)
      rw [hRelation_2, hDerivationIdentity_21] at hEval
      have hinv : (derivationInProof_2 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ hDmem (by rw [hAevalIdentity_31]; exact hDl)
      have hmem : matrixVandermondeEq f ∈ z.A := by
        have h := hptImpl.2.2 f
        have hq : matrixVandermondeEq f = (derivationInProof_2 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            evalDerivation (algebraMap F K ∘ c') (x' ∘ e) (derivationInProof_2 (algebraMap F K ∘ c') x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ hptImpl.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv hEmem
      refine ⟨hmem, ?_⟩
      rw [← hAevalIdentity_31, ← algebraMapInProof_2 z hDmem hmem, hptImpl.2.2 f, hEval]
    have hWx : evalDerivation c' (x ∘ e) (derivationInProof_2 c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, hOrder⟩ := algebraMapIdentity_111 z hF c' (x' ∘ e) (fun i => hxA _) hRingKrullDim 𝓜.W
      rw [hRelation_2, hDerivationIdentity_21, hptImpl.2.1, valueEqZero_2] at hOrder
      exact hOrder.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, derivationInProof_2 c' x θ, fun f => z.val (matrixVandermondeEq f),
        co, sym,
      ⟨hAddBound_21.1, hAddBound_21.2.1.trans hPowEqHmono, fun k => (hAddBound_21.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hPowEqHmono) (by positivity))⟩,
      isAdmissibleInProof_4 (hPowEqLeTrans_9.trans (hitImpl 6 (by omega))) hSymHuniv_2,
          ⟨isUnit_iff_ne_zero.mpr hDl, hWx, fun f => (hValuationIdentity_4 f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show matrixVandermondeEq (co l) = x' l from congrFun hSymHuniv l, (hx l).2]
    · intro f
      have hq := quotOfSizeElim c' x e θ (𝓜.el f) 𝓜.dl (boundedDegree encodeInProof_9 hθ)
          (hSymHuniv_2.2.2.2.2.2.1 f)
        hSymHuniv_2.2.2.2.1 hDl (hValuationIdentity_4 f).2
      have hFinrankIdentity := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at hFinrankIdentity
      simp only [Sum.elim_inl, Sum.elim_inr] at hFinrankIdentity
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (powBoundInProof_279 hcastInProof N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := powBoundInProof_6 hcastInProof (i := 2) (j := 2) le_rfl hPowEqLeTrans_9
        rw [← Function.iterate_add_apply] at h
        exact le_trans (hcastInProof.1 hsq) h
      have hMap_15 : G g ≤ G^[8] g := by
        have h := powBoundInProof_6 hcastInProof (i := 1) (j := 8) (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have frameInProof_17 : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact h9Impl g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (addBound_178 hcastInProof (by omega) hMap_15).trans frameInProof_17
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun l _ => valueNonneg_54 _
      rw [← add_assoc] at hFinrankIdentity
      exact hFinrankIdentity.trans (addBound_102 hS hX hC hM)
    · intro S _ c'' T Θ v' hsatImpl hpt'
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' hsatImpl hpt'
      refine ⟨h1, fun f => ?_, fun h hh listHeightLog => ?_⟩
      · simpa only [derivationIdentity_22] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [hAevalIdentity_4]; exact hBoundedDegreeIdentity_9 h hh listHeightLog)
        rwa [derivationIdentity_22] at h4

end Arithmetic.V.GrowthSteps
