import P.AbcPolynomialMethod.EffectiveAlgebraBounds.MonotoneConditionCondition
import P.AbcPolynomialMethod.EffectiveAlgebraBounds.SupportCoeff

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra
open Arithmetic MvPolynomial NumberField _root_.AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm NumberFieldAbc.GrowthSteps
open Fintype (card)

namespace TrailingCoeffNonzeroIffNonzeroTheory

section Point
variable {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F)

theorem evalIdentity_13 (y : z.A) : z.val y = z.φ y := by
  simp [Arithmetic.V.PointImpl.val]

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
    z.A.subtype.comp (polynomialMvPolynomial_19 z hF c u hu) = mvPolynomialInProof_13 (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [polynomialMvPolynomial_19, mvPolynomialInProof_13]
  · rintro (k | i) <;> simp [polynomialMvPolynomial_19, mvPolynomialInProof_13]

theorem derivationIdentity_33 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (polynomialMvPolynomial_19 z hF c u hu) = mvPolynomialInProof_13 c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [polynomialMvPolynomial_19, mvPolynomialInProof_13]
  · rintro (k | i)
    · simp only [polynomialMvPolynomial_19, RingHom.comp_apply, mvPolynomialInProof_13, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← evalIdentity_13]
      exact (hF _).2
    · simp only [polynomialMvPolynomial_19, RingHom.comp_apply, mvPolynomialInProof_13, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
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
      RingHom.coe_coe, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← evalIdentity_13]
    exact (hF f).2
  · intro i
    simp only [mvPolynomialInProof_443, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_X, Function.comp_apply]
    rw [← evalIdentity_13]

theorem derivationIdentity_31 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    mvPolynomialInProof_13 (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (mvPolynomialInProof_13 (algebraMap F K ∘ c) u
        P) =
        mvPolynomialInProof_13 c (z.val ∘ u) P := by
  have e1 : mvPolynomialInProof_13 (algebraMap F K ∘ c) u P = (polynomialMvPolynomial_19 z hF c u hu P : K) :=
    (RingHom.congr_fun (subtypeEqDerivation z hF c u hu) P).symm
  refine ⟨e1 ▸ (polynomialMvPolynomial_19 z hF c u hu P).2, ?_⟩
  rw [e1, evalIdentity_13, ← RingHom.comp_apply, derivationIdentity_33 z hF c u hu]

theorem algebraMapIdentity_111 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    evalMvPolynomial (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (evalMvPolynomial (algebraMap F K ∘ c) u Θ q) = evalMvPolynomial c (z.val ∘ u)
          (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (polynomialMvPolynomial_19 z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (mvPolynomialInProof_13 (algebraMap F K ∘ c) u)
      Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← subtypeEqDerivation z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (mvPolynomialInProof_13 c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← derivationIdentity_33 z hF c u hu]
    · simp [ψ, evalIdentity_13 z ⟨Θ, hΘ⟩]
  have e1 : evalMvPolynomial (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1
      q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, evalIdentity_13, ← RingHom.comp_apply, h2]
  rfl

theorem evalIdentity_87 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val
          y) := by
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
    mvPolynomialInProof_13 c x P = aeval (Sum.elim c x) P := by
  rw [mvPolynomialInProof_13, aeval_def, algebraMap_int_eq]
  rfl

theorem derivationIdentity_22 {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : mvPolynomialInProof_13 c x (rename (Sum.map j id) P) = mvPolynomialInProof_13 (c
        ∘ j) x P := by
  rw [derivationEqAeval, derivationEqAeval, aeval_rename, Sum.elim_comp_map]
  rfl

theorem aevalIdentity_15 {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c P) = mvPolynomialInProof_13 (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, mvPolynomialInProof_13]
  | add p q hp hq => simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [mvPolynomialInProof_13]

theorem aevalEqDerivation_4 (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c P) = mvPolynomialInProof_13 c u P :=
  aevalIdentity_15 c u P

theorem algebraMapEqMvPolynomial {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K)
        (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem pderivMapMvPolynomialGt {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : AevalPderivCondition T (fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst (algebraMap F K ∘ c) (ρ i)) x) :
        AevalPderivCondition T (fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (ρ i)) x := by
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
    aeval (fun o => o.elim y fun t => w (index e t)) (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c P) =
        (polynomialMvPolynomial_13 e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, polynomialMvPolynomial_13, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_add, Polynomial.map_add, Polynomial.eval₂_add,
        polynomialMvPolynomial_13] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul,
        polynomialMvPolynomial_13] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [zMod_8, mvPolynomialToSumCoordinateRing, optionEquivLeft_X_some]
    · simp [zMod_8, mvPolynomialToSumCoordinateRing, optionEquivLeft_X_none]
    · simp [zMod_8, mvPolynomialToSumCoordinateRing, optionEquivLeft_X_some]

end relationInProof_2

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem arithmeticOne {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : MvPolynomialTotalDegreeCondition_4 d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : MvPolynomialTotalDegreeCondition_4 d' r' t :=
  let ⟨H, h0, hdegImpl, hc, hvImpl⟩ := h
  ⟨H, h0, hdegImpl.trans hd, fun α => (hc α).trans hr, hvImpl⟩

theorem filterUniv (relation : NumberFieldMvPolynomialCondition_13) (z : Arithmetic.V.PointImpl K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : Bounded g P) (hP0 :
        JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval
        (fun o => o.elim y fun t => x' t) (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c P) = 0) :
    MvPolynomialTotalDegreeCondition_4 g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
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
  have hq : filterInProof.coeff k = JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.optionEquivLeftInProof
      (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename hP _)).2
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
  ⟨hq.1.trans h, fun k => JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree h (hq.2 k)⟩

theorem isAdmissibleInProof_4 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ
    Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (hvImpl : IsAdmissibleImpl g 𝓜 I) : IsAdmissibleImpl g' 𝓜 I :=
  ⟨hvImpl.1, hvImpl.2.1, hvImpl.2.2.1.trans h, JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree h hvImpl.2.2.2.1,
      boundedDegree_7 h hvImpl.2.2.2.2.1,
    fun f => boundedDegree_7 h (hvImpl.2.2.2.2.2.1 f), fun β =>
        JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree h (hvImpl.2.2.2.2.2.2 β)⟩

theorem valueNonneg_54 [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem quotOfSizeElim {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : Bounded N θ) (hOneIdentity_13 : NatDegreeBoundedDegreeCondition N el) (hdl : Bounded N dl) {v : F}
    (hD : mvPolynomialInProof_13 c (x ∘ e) dl ≠ 0)
    (hvImpl : mvPolynomialInProof_13 c (x ∘ e) dl * v = evalMvPolynomial c (x ∘ e) (mvPolynomialInProof_13 c x θ) el)
             :
    QuotOfSize ((N + 1) ^ 2) (Sum.elim c x) v := by
  have hAevalIdentity_4 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = mvPolynomialInProof_13 c (x ∘ e) P := by
    intro P
    rw [aeval_rename, derivationEqAeval, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      mvPolynomialInProof_13 c (x ∘ e) :=
    RingHom.ext fun P => by simpa using hAevalIdentity_4 P
  have hdegImpl := hOneIdentity_13.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree ?_ (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_2
        _ _ fun i hi =>
      JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (?_ : N + i * N ≤ N + N * N)
          (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3 (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename
              (hOneIdentity_13.2 i) _) (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_4 hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
      (by nlinarith) (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename hdl _)
  · rw [hAevalIdentity_4]
    exact hD
  · rw [hAevalIdentity_4, hvImpl]
    unfold evalMvPolynomial
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← derivationEqAeval]

end Model

end TrailingCoeffNonzeroIffNonzeroTheory

end ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra
