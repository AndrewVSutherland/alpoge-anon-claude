import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech

noncomputable section

open scoped LaurentSeries
open Polynomial

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsDomainIsIntegrallyClosedCondition_2.EtaleChart
open GenusImpl GenusImpl.NormalForms

variable {R : Type} [CommRing R]

private def mvPolynomialInProof_534 : MvPolynomial (Fin 2) R →ₐ[R] R[X][X] := MvPolynomial.aeval ![C X, X]

private def mvPolynomialInProof_571 : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private theorem mvPolynomialEqP (p : R[X][X]) : mvPolynomialInProof_534 (mvPolynomialInProof_571 p) = p := by
  have h : (mvPolynomialInProof_534.toRingHom.comp mvPolynomialInProof_571 : R[X][X] →+* R[X][X]) = RingHom.id _ := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext r
      simp [mvPolynomialInProof_571, mvPolynomialInProof_534, Polynomial.algebraMap_apply]
    · simp [mvPolynomialInProof_571, mvPolynomialInProof_534]
    · simp [mvPolynomialInProof_571, mvPolynomialInProof_534]
  exact RingHom.congr_fun h p

private theorem mvPolynomialEqDerivative_6 (G : MvPolynomial (Fin 2) R) :
    mvPolynomialInProof_534 (MvPolynomial.pderiv 1 G) = derivative (mvPolynomialInProof_534 G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [mvPolynomialInProof_534, Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, derivative_mul, hp]
    fin_cases n <;> simp [mvPolynomialInProof_534, MvPolynomial.pderiv_X] <;> ring

private theorem evalEqMvPolynomial_16 {T : Type} [CommRing T] [Algebra R T] (y z : T) (G : MvPolynomial (Fin 2) R) :
    eval₂ (eval₂RingHom (algebraMap R T) y) z (mvPolynomialInProof_534 G) = MvPolynomial.aeval ![y, z] G := by
  have h : ((eval₂RingHom (eval₂RingHom (algebraMap R T) y) z).comp mvPolynomialInProof_534.toRingHom :
      MvPolynomial (Fin 2) R →+* T) = (MvPolynomial.aeval ![y, z]).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [mvPolynomialInProof_534, Polynomial.algebraMap_apply]
    · fin_cases i <;> simp [mvPolynomialInProof_534]
  exact RingHom.congr_fun h G

private theorem mvPolynomialEqEval_34 {T : Type} [CommRing T] [Algebra R T] (y z : T) (p : R[X][X]) :
    MvPolynomial.aeval ![y, z] (mvPolynomialInProof_571 p) = eval₂ (eval₂RingHom (algebraMap R T) y) z p := by
  have h : ((MvPolynomial.aeval ![y, z]).toRingHom.comp mvPolynomialInProof_571 : R[X][X] →+* T) =
      eval₂RingHom (eval₂RingHom (algebraMap R T) y) z := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext r
      simp [mvPolynomialInProof_571]
    · simp [mvPolynomialInProof_571]
    · simp [mvPolynomialInProof_571]
  exact RingHom.congr_fun h p

private theorem mvPolynomialEqMonomial_15 (m : Fin 2 →₀ ℕ) (c : R) :
    mvPolynomialInProof_534 (MvPolynomial.monomial m c) = C (C c * X ^ (m 0)) * X ^ (m 1) := by
  simp only [mvPolynomialInProof_534, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_apply, C_mul, C_pow,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

private theorem mvPolynomialMonic {a b : ℕ} (ha : 0 < a) {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (hF : MvPolynomialAevalCondition_4 a b y z F) : (mvPolynomialInProof_534 F).Monic := by
  classical
  obtain ⟨G, hG⟩ : ∃ G, G = F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b := ⟨_, rfl⟩
  have hFG : F = MvPolynomial.X 1 ^ a + (G - MvPolynomial.X 0 ^ b) := by rw [hG]; ring
  have hdegImpl : (mvPolynomialInProof_534 G).degree < a := by
    rw [G.as_sum, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_)
    intro m hm
    have hw := hF.2 m (hG ▸ hm)
    have hm1 : m 1 < a := by
      by_contra h
      push Not at h
      have : a * b ≤ m 1 * b := Nat.mul_le_mul_right _ h
      omega
    rw [mvPolynomialEqMonomial_15]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast hm1)
  have hClosedBallMembership : (mvPolynomialInProof_534 (MvPolynomial.X 0 ^ b : MvPolynomial (Fin 2) R)).degree < a := by
    have : mvPolynomialInProof_534 (MvPolynomial.X 0 ^ b : MvPolynomial (Fin 2) R) = C (X ^ b) := by simp [mvPolynomialInProof_534, C_pow]
    rw [this]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast ha)
  have hX1 : mvPolynomialInProof_534 (MvPolynomial.X 1 ^ a : MvPolynomial (Fin 2) R) = X ^ a := by
    simp [mvPolynomialInProof_534]
  rw [hFG, map_add, map_sub, hX1]
  exact monic_X_pow_add (lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hdegImpl hClosedBallMembership))

private theorem smoothInProof_11 (T : Type) [CommRing T] [Algebra R T] [Subsingleton T] :
    Algebra.Smooth R T := by
  rw [← RingHom.smooth_algebraMap]
  let ψ : Localization.Away (0 : R) →+* T :=
    IsLocalization.Away.lift (0 : R) (g := algebraMap R T) (isUnit_of_subsingleton _)
  have hψ : Function.Bijective ψ := by
    have : Subsingleton (Localization.Away (0 : R)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (0 : R)) ⟨1, pow_one _⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun t => ⟨0, Subsingleton.elim _ _⟩⟩
  have h : algebraMap R T = ψ.comp (algebraMap R (Localization.Away (0 : R))) :=
    RingHom.ext fun _ => Subsingleton.elim _ _
  rw [h]
  exact (RingHom.Smooth.holdsForLocalizationAway _ (0 : R)).comp (RingHom.Smooth.of_bijective hψ)

set_option maxHeartbeats 800000 in
theorem smoothLocalization_2 (hS : NormedAddCommGroupInnerProduct_4) [IsDomain R] {g : ℕ} {D : MvPolynomialPolynomialConstBallData R g} {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) {y z : R⸨X⸩} (hy : y ∈ D.ring) (hz : z ∈ D.ring) (hymImpl : CoeffCondition_2 a y)
    (hzmImpl : CoeffCondition_2 b z) {F : MvPolynomial (Fin 2) R} (hF : MvPolynomialAevalCondition_4 a b y z F)
    (hcondImpl : ∀ x ∈ D.ring, MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F) * x ∈
      Algebra.adjoin R ({y, z} : Set R⸨X⸩)) :
    Algebra.Smooth R (Localization.Away
      (MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] (MvPolynomial.pderiv 1 F))) := by
  classical
  set P : D.ring := MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] (MvPolynomial.pderiv 1 F) with hPdef
  have hcoe : ∀ G : MvPolynomial (Fin 2) R,
      ((MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] G : D.ring) : R⸨X⸩) = MvPolynomial.aeval ![y, z] G := by
    intro G
    have hvImpl : (fun i => D.ring.val (![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    change D.ring.val _ = _
    rw [MvPolynomial.comp_aeval_apply, hvImpl]
  by_cases hP0 : P = 0
  · have : Subsingleton (Localization.Away P) :=
      IsLocalization.subsingleton (M := Submonoid.powers P) ⟨1, by simp [hP0]⟩
    exact smoothInProof_11 _
  set T := Localization.Away P
  set sqrtInProof_4 : T := algebraMap D.ring T ⟨y, hy⟩
  set sqrtInProof_5 : T := algebraMap D.ring T ⟨z, hz⟩
  let _ : Algebra R[X] T := (eval₂RingHom (algebraMap R T) sqrtInProof_4).toAlgebra
  have hST : algebraMap R[X] T = eval₂RingHom (algebraMap R T) sqrtInProof_4 := rfl
  have : IsScalarTower R R[X] T := IsScalarTower.of_algebraMap_eq fun r => by
    rw [hST, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coe_eval₂RingHom, eval₂_C]
  let ev : R[X][X] →+* D.ring := eval₂RingHom (eval₂RingHom (algebraMap R D.ring) ⟨y, hy⟩) ⟨z, hz⟩
  have hcomp : (algebraMap D.ring T).comp (eval₂RingHom (algebraMap R D.ring) ⟨y, hy⟩) = algebraMap R[X] T := by
    refine Polynomial.ringHom_ext' ?_ ?_
    · ext r
      simp [hST, ← IsScalarTower.algebraMap_apply]
    · simp [hST, sqrtInProof_4]
  have key : ∀ p : R[X][X], aeval sqrtInProof_5 p = algebraMap D.ring T (ev p) := by
    intro p
    rw [aeval_def, ← hcomp]
    exact (Polynomial.hom_eval₂ p _ _ _).symm
  have logHeightLeFinrank : ∀ G : MvPolynomial (Fin 2) R, ev (mvPolynomialInProof_534 G) = MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] G :=
    fun G => evalEqMvPolynomial_16 _ _ G
  let ToRToRIdentityCondition : StandardEtalePair R[X] :=
    { f := mvPolynomialInProof_534 F, monic_f := mvPolynomialMonic ha hF, g := derivative (mvPolynomialInProof_534 F), cond := ⟨1, 0, 1, by ring⟩ }
  have hgPImpl : aeval sqrtInProof_5 ToRToRIdentityCondition.g = algebraMap D.ring T P := by
    change aeval sqrtInProof_5 (derivative (mvPolynomialInProof_534 F)) = _
    rw [key, ← mvPolynomialEqDerivative_6, logHeightLeFinrank]
  have hmapImpl : ToRToRIdentityCondition.HasMap sqrtInProof_5 := by
    refine ⟨?_, ?_⟩
    · change aeval sqrtInProof_5 (mvPolynomialInProof_534 F) = 0
      rw [key, logHeightLeFinrank]
      have h0 : MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] F = 0 := Subtype.ext (by rw [hcoe]; exact hF.1)
      rw [h0, map_zero]
    · rw [hgPImpl]
      exact IsLocalization.Away.algebraMap_isUnit P
  let φ := ToRToRIdentityCondition.lift sqrtInProof_5 hmapImpl
  have hInjectiveIdentity_43 : Function.Injective (algebraMap D.ring T) :=
    IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors hP0)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    let PrImpl : StandardEtalePresentation R[X] ToRToRIdentityCondition.Ring :=
      { P := ToRToRIdentityCondition, x := ToRToRIdentityCondition.X, hasMap := ToRToRIdentityCondition.hasMap_X, lift_bijective := by
          rw [ToRToRIdentityCondition.lift_X_left]
          exact Function.bijective_id }
    obtain ⟨p, n, hpn⟩ := PrImpl.exists_mul_aeval_x_g_pow_eq_aeval_x w
    have h1 : aeval sqrtInProof_5 p = 0 := by
      have := congrArg φ hpn
      rw [map_mul, hw, zero_mul, ← Polynomial.aeval_algHom_apply] at this
      have hx : φ PrImpl.x = sqrtInProof_5 := ToRToRIdentityCondition.lift_X sqrtInProof_5 hmapImpl
      rw [hx] at this
      exact this.symm
    rw [key] at h1
    have h2 : ev p = 0 := hInjectiveIdentity_43 (by rw [h1, map_zero])
    have h3 : MvPolynomial.aeval ![y, z] (mvPolynomialInProof_571 p) = 0 := by
      rw [← hcoe, mvPolynomialEqEval_34]
      exact congrArg Subtype.val h2
    have h4 : mvPolynomialInProof_534 F ∣ p := by
      have := (hS.relation R a b y z ha hb hab hymImpl hzmImpl).2.2.1 F (mvPolynomialInProof_571 p) hF h3
      simpa [mvPolynomialEqP] using map_dvd mvPolynomialInProof_534 this
    obtain ⟨c, rfl⟩ := h4
    have h5 : aeval ToRToRIdentityCondition.X (mvPolynomialInProof_534 F * c) = 0 := by
      rw [map_mul]
      have : aeval ToRToRIdentityCondition.X ToRToRIdentityCondition.f = 0 := ToRToRIdentityCondition.hasMap_X.1
      rw [show ToRToRIdentityCondition.f = mvPolynomialInProof_534 F from rfl] at this
      rw [this, zero_mul]
    have h6Impl : w * aeval ToRToRIdentityCondition.X ToRToRIdentityCondition.g ^ n = 0 := by rw [show PrImpl.g = ToRToRIdentityCondition.g from rfl, show PrImpl.x = ToRToRIdentityCondition.X from rfl] at hpn; rw [hpn, h5]
    exact ((ToRToRIdentityCondition.hasMap_X.2.pow n).mul_left_eq_zero).1 h6Impl
  have hsurj : Function.Surjective φ := by
    have hAB : Algebra.adjoin R ({y, z} : Set R⸨X⸩) ≤ D.ring :=
      Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hy, Set.singleton_subset_iff.2 hz⟩)
    have hA : ∀ c (hc : c ∈ Algebra.adjoin R ({y, z} : Set R⸨X⸩)),
        algebraMap D.ring T ⟨c, hAB hc⟩ ∈ φ.range := by
      intro c hc
      induction hc using Algebra.adjoin_induction with
      | mem c hc =>
        rcases hc with rfl | rfl
        · exact ⟨algebraMap R[X] ToRToRIdentityCondition.Ring X, (φ.commutes X).trans (by rw [hST, coe_eval₂RingHom, eval₂_X])⟩
        · exact ⟨ToRToRIdentityCondition.X, ToRToRIdentityCondition.lift_X sqrtInProof_5 hmapImpl⟩
      | algebraMap r =>
        refine ⟨algebraMap R[X] ToRToRIdentityCondition.Ring (C r), (φ.commutes (C r)).trans ?_⟩
        rw [hST, coe_eval₂RingHom, eval₂_C, IsScalarTower.algebraMap_apply R D.ring T]
        rfl
      | add c d hc hd ihc succInProof_14 =>
        have : (⟨c + d, hAB (add_mem hc hd)⟩ : D.ring) = ⟨c, hAB hc⟩ + ⟨d, hAB hd⟩ := rfl
        rw [this, map_add]
        exact add_mem ihc succInProof_14
      | mul c d hc hd ihc succInProof_14 =>
        have : (⟨c * d, hAB (mul_mem hc hd)⟩ : D.ring) = ⟨c, hAB hc⟩ * ⟨d, hAB hd⟩ := rfl
        rw [this, map_mul]
        exact mul_mem ihc succInProof_14
    obtain ⟨L, hL⟩ : ∃ L, algebraMap D.ring T P * L = 1 ∧ L ∈ φ.range := by
      refine ⟨φ ↑ToRToRIdentityCondition.hasMap_X.2.unit⁻¹, ?_, ⟨_, rfl⟩⟩
      rw [← hgPImpl]
      have hx : φ ToRToRIdentityCondition.X = sqrtInProof_5 := ToRToRIdentityCondition.lift_X sqrtInProof_5 hmapImpl
      rw [← hx, Polynomial.aeval_algHom_apply, ← map_mul, IsUnit.mul_val_inv, map_one]
    have hb' : ∀ x : D.ring, algebraMap D.ring T x ∈ φ.range := by
      intro x
      have hx := hcondImpl x x.2
      have hPx : (⟨_, hAB hx⟩ : D.ring) = P * x :=
        Subtype.ext (by rw [Subalgebra.coe_mul, hPdef, hcoe])
      have h1 := hA _ hx
      rw [hPx] at h1
      have : algebraMap D.ring T x = algebraMap D.ring T (P * x) * L := by
        rw [map_mul, mul_comm (algebraMap D.ring T P), mul_assoc, hL.1, mul_one]
      rw [this]
      exact mul_mem h1 hL.2
    intro t
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers P) t
    obtain ⟨n, hn⟩ := s.2
    have : IsLocalization.mk' T x s = algebraMap D.ring T x * L ^ n := by
      rw [IsLocalization.mk'_eq_iff_eq_mul, ← hn, mul_assoc, map_pow, ← mul_pow, mul_comm L, hL.1, one_pow,
        mul_one]
    change ∃ a, φ a = IsLocalization.mk' T x s
    rw [this]
    exact mul_mem (hb' x) (pow_mem hL.2 n)
  have e : ToRToRIdentityCondition.Ring ≃ₐ[R[X]] T := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have : Algebra.Smooth R[X] T := Algebra.Smooth.of_equiv e
  have : Algebra.Smooth R R[X] := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv R Unit)
  exact Algebra.Smooth.comp R R[X] T

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsDomainIsIntegrallyClosedCondition_2.EtaleChart
