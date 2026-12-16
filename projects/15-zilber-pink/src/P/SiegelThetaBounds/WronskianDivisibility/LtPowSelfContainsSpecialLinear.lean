import P.SiegelThetaBounds.WronskianDivisibility.IsHomogeneousIsDomain
import P.SiegelThetaBounds.WronskianDivisibility.DvdOfMulRightDvdDvdOfMulLeftDvd
import P.SiegelThetaBounds.WronskianDivisibility.ProdApplyPderiv
import P.SiegelThetaBounds.WronskianDivisibility.ResidualByPow

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.submoduleInProof_11.idealMvPowerSeries
open Matrix MvPolynomial PureShimura PureShimura.Dt PureShimura.H ValInvImpTheory
open PureShimura.HeckeWronskians hiding IsAlgebraicSubringCondition
open PureShimuraBounds.H (Le)
open SiegelModularVarieties.IntegralClosureBounds (MonicNatDegreeCondition_2 mvPolynomialInProof_8)
open PureShimura.AutomorphicForms.P (subalgebraInProof_6)

def LtPowSelfContainsSpecialLinear (b : ℕ) (f : ℕ → ℕ) : Prop := ∀ q, f q ≤ (q + 2) ^ b
section
variable {R j k : ℕ} {f g : ℕ → ℕ}
theorem aGt_5 {a : ℕ} (h : a ≤ A j R) : LtPowSelfContainsSpecialLinear (A j R) fun _ => a := fun q =>
  h.trans (Nat.lt_pow_self (by omega)).le
theorem qGt_3 (B : ContainsSpecialLinearImpl R) : LtPowSelfContainsSpecialLinear (A j R) fun q => q := fun q =>
  (Nat.le_add_right q 2).trans (Nat.le_self_pow (by have := ValInvImpTheory.coeffEqSupport (j := j) B (show 1 ≤ 65536 by norm_num); omega) _)
theorem powLePowRightContainsSpecialLinear (h : LtPowSelfContainsSpecialLinear (A j R) f) (e : j ≤ k) : LtPowSelfContainsSpecialLinear (A k R) f := fun q =>
  (h q).trans (Nat.pow_le_pow_right (by omega) (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe e))
theorem addGtMul_8 (B : ContainsSpecialLinearImpl R) (h : LtPowSelfContainsSpecialLinear (A j R) f) (h' : LtPowSelfContainsSpecialLinear (A j R) g) : LtPowSelfContainsSpecialLinear (A (j + 1) R) fun q => f q * g q := fun q =>
  (Nat.mul_le_mul (h q) (h' q)).trans ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) (ValInvImpTheory.ad B le_rfl le_rfl)))
theorem addGtPow_4 (B : ContainsSpecialLinearImpl R) (h : LtPowSelfContainsSpecialLinear (A j R) f) (m : ℕ) (hm : m ≤ A j R) : LtPowSelfContainsSpecialLinear (A (j + 1) R) fun q => f q ^ m := fun q =>
  (Nat.pow_le_pow_left (h q) m).trans ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) (ValInvImpTheory.evalGtIdentity B le_rfl hm)))
theorem addGt_151 (B : ContainsSpecialLinearImpl R) (h : LtPowSelfContainsSpecialLinear (A j R) f) (h' : LtPowSelfContainsSpecialLinear (A j R) g) : LtPowSelfContainsSpecialLinear (A (j + 1) R) fun q => f q + g q := fun q =>
  (Nat.add_le_add (h q) (h' q)).trans ((by rw [pow_succ', ← two_mul]; exact Nat.mul_le_mul_right _ (by omega) :
    (q + 2) ^ A j R + (q + 2) ^ A j R ≤ (q + 2) ^ (A j R + 1)).trans
      (Nat.pow_le_pow_right (by omega) (ValInvImpTheory.ad B le_rfl (ValInvImpTheory.coeffEqSupport B (by norm_num)))))
end

theorem impOfNatLe_7 {z : ℂ} {R R' : ℕ} (l : R ≤ R') (h : PureShimuraBounds.IsAlgebraicSubringCondition R z) : PureShimuraBounds.IsAlgebraicSubringCondition R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem submoduleInProof_668 {α : Type} [LstSubgroupCondition ℂ α] {R R' : ℕ} {S : α → Prop} (l : R ≤ R') (h : ElimCardValuationSubringCondition R S) : ElimCardValuationSubringCondition R' S :=
  fun w a w' a' e => h w a w' a' fun P Q p q =>
    e P Q ⟨p.1.trans l, fun m => impOfNatLe_7 l (p.2 m)⟩ ⟨q.1.trans l, fun m => impOfNatLe_7 l (q.2 m)⟩

section
variable {κ S A : Type} [Fintype κ] [CommRing S] [CommRing A] (Φ Ψ : MvPolynomial κ S →+* A) {e : A}
  (hC : Φ.comp C = Ψ.comp C) (hX : ∀ i, Φ (.X i) = e * Ψ (.X i))
include hC hX
theorem powIdentity_806 {P : MvPolynomial κ S} {n : ℕ} (h : P.IsHomogeneous n) : Φ P = e ^ n * Ψ P := by
  rw [map_mvPolynomial_eq_eval₂ Φ, map_mvPolynomial_eq_eval₂ Ψ, eval₂_eq', eval₂_eq', Finset.mul_sum, hC]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simp only [hX, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, show ∑ i, d i = n by simpa using this]
  ring
theorem evalEqNatDegree_2 {j : ℕ} {p : Polynomial (MvPolynomial κ S)} (h : IsHomogeneousIsNoetherianRing j p) (y : A) :
    p.eval₂ Φ (e ^ j * y) = e ^ (j * p.natDegree) * p.eval₂ Ψ y := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [powIdentity_806 Φ Ψ hC hX (h i), l, Nat.add_sub_cancel_left]
  ring
end

theorem submoduleInProof_453 (ch : PureShimura.N.EqvSymCondition) (addBound_3 : PureShimura.F.LieSubmoduleCondition) (zilberPinkConjectureEqToL : PureShimura.F.SubringLinearIndependentCondition) (subringInProof_501 : PureShimura.AutomorphicForms.SubalgebraCastGtCondition) (cn : PureShimura.AutomorphicForms.BasisAevalIdentityCondition)
    (cos : PureShimura.HeckeWronskians.KernelIsMarkovKernelCondition) (sym : PureShimura.HeckeWronskians.SubmoduleMvPolynomialCondition_2) (boundedDegreeRename_2 : PureShimura.HeckeWronskians.MeasurableCondition_2) (padicAlgCl_2 : PureShimuraBounds.submoduleInProof_11.SubalgebraIsDomainCondition) (rel : PureShimuraBounds.submoduleInProof_11.MvPolynomialCardCondition) (mvPolynomialPolynomial_7 : PureShimuraBounds.submoduleInProof_11.MatrixConditionIsDomainCondition)
    (evalEqDerivative_2 : PureShimuraBounds.submoduleInProof_11.FiniteDimensionalMatrixCondition) : PureShimuraBounds.submoduleInProof_11.PlaceGenusCondition := fun D C c k wt R ζ z y α hJImpl supportEqUpdate => by
  classical
  have B : ContainsSpecialLinearImpl R := hJImpl.sd.1.1
  have hn : D.n ≤ A 0 R := hJImpl.sd.1.2.1.1
  have hr : c.N + k + C.r 3 ≤ R := hJImpl.sd.2.2.2
  obtain ⟨Ω, _, _, submoduleInProof_30, τ, e, K, c₀, t, dom, loc, e0, ⟨mulLeCast, hc₀⟩, tendstoGtAtTop_2, tt, ⟨I, hI⟩, sz⟩ := padicAlgCl_2 D C c k wt R ζ z y α hJImpl
  replace boundedDegreeRename_2 := fun q g (h : Dd D q g) => boundedDegreeRename_2 D C c k wt g h.1.1
  have h1 : c.N + 1 ≤ A 1 R := ValInvImpTheory.ad (j := 0) B (show c.N ≤ R by omega) (ValInvImpTheory.coeffEqSupport B (by norm_num))
  have hk : k ≤ A 1 R := ValInvImpTheory.powIdentity_2 (show k ≤ R by omega)
  have hr1 : C.r 3 ≤ A 1 R := ValInvImpTheory.powIdentity_2 (show C.r 3 ≤ R by omega)
  have hjR : (c.N + 1) * k + 1 ≤ A 3 R := ValInvImpTheory.ad B (ValInvImpTheory.evalGtIdentity B h1 hk) (ValInvImpTheory.coeffEqSupport B (by norm_num))
  have hIR : Fintype.card (toLexInProof C c) ≤ A 3 R := by
    simp only [toLexInProof, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.finrankEqSubmodule B hr1 h1) (ValInvImpTheory.evalGtIdentity B h1 hr1)
  obtain ⟨j, hj⟩ : ∃ j, (c.N + 1) * k + 1 = j := ⟨_, rfl⟩
  rw [hj] at hjR
  simp only [hj] at sz boundedDegreeRename_2 ⊢
  generalize bbImpl C c k = β at sz boundedDegreeRename_2 ⊢
  have isHomogeneousIdentity : ∀ i, D.subringInProof_4 3 (k * 1) (polynomialMvPolynomial C i) := fun i => (wt.2 1 _).2 ⟨.X i, isHomogeneous_X _ i, fun x _ => (eval_X (f := C.θ 3 x) i).symm⟩
  let ev : MatrixMvPolynomialCondition D.n ℝ → subalgebraInProof_6 D →+* ℂ := fun x => (Pi.evalRingHom (fun _ => ℂ) x).comp (subalgebraInProof_6 D).val.toRingHom
  have fderivEqAdd : ∀ {κ : Type} (u : κ → Fin (C.r 3)) x, (ev x).comp (aeval (t ∘ u) : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom =
      eval fun o => C.θ 3 x (u o) := fun u x => ringHom_ext (fun a => (congrArg (ev x) (aeval_C _ a)).trans (eval_C a).symm)
    fun o => (congrArg (ev x) (aeval_X _ o)).trans ((congrFun (tt _) x).trans (eval_X (f := fun o => C.θ 3 x (u o)) o).symm)
  have hC : ∀ {κ : Type} (u : κ → Fin (C.r 3)), ((aeval fun o => e * τ (t (u o))).toRingHom.comp MvPolynomial.C : ℂ →+* Ω) =
      (τ.toRingHom.comp (aeval (t ∘ u)).toRingHom).comp MvPolynomial.C := fun u => RingHom.ext fun a => by simp
  have hX : ∀ {κ : Type} (u : κ → Fin (C.r 3)) i, (aeval (R := ℂ) fun o => e * τ (t (u o))).toRingHom (.X i) =
      e * (τ.toRingHom.comp (aeval (R := ℂ) (t ∘ u)).toRingHom) (.X i) := fun u i => by simp
  have cone : addSubgroupLam (MatrixSubmoduleMvPolynomialCondition D (C.θ 3)) := fun p ⟨x, m, s, s0, hp⟩ s' powNeZero_40 =>
    ⟨x, m, s' * s, mul_ne_zero powNeZero_40 s0, by rw [hp, smul_smul]⟩
  obtain ⟨c₁, hc₁, ord⟩ := mvPolynomialPolynomial_7 Ω _ submoduleInProof_30 dom loc _ (fun i => e * τ (t i)) I (A 21 R) (ValInvImpTheory.factorialBound B)
      (ValInvImpTheory.powIdentity_2 (by simp only [Fintype.card_fin]; omega)) hI fun a => by
    obtain ⟨P, p0, v⟩ := AdelicGaloisAction.EvalZeroDenseComplSingletonTheory.rel subringInProof_501 zilberPinkConjectureEqToL three_pos dvd_rfl (AutomorphicForms.IntermediateFieldAdjoinCondition.minpolyIdentityIdentity_3 ch addBound_3 c)
      (G := fun o => polynomialMvPolynomial C (o.elim a I)) fun o => isHomogeneousIdentity _
    obtain ⟨e', heImpl, Q, q0, h, w⟩ := rel (Fin (C.r 3)) (Option (Fin (c.N + 1))) (MatrixSubmoduleMvPolynomialCondition D (C.θ 3)) (Option.elim · a I) (A 1 R)
      (ValInvImpTheory.factorialBound B) (le_trans (by simp only [Fintype.card_fin, Fintype.card_option]; omega)
        (ValInvImpTheory.ad (j := 0) B (le_refl R) (ValInvImpTheory.coeffEqSupport B (show 2 ≤ 65536 by norm_num))))
      (submoduleInProof_668 (ValInvImpTheory.powIdentity_2 (j := 1) le_rfl) supportEqUpdate) cone ⟨P, p0, by rintro _ ⟨x, m, s, -, rfl⟩; exact v x m s⟩
    exact ⟨e', heImpl.trans_eq ValInvImpTheory.addIdentity_4, Q, q0, h, (powIdentity_806 _ _ (hC (Option.elim · a I)) (hX _) h).trans (mul_eq_zero_of_right _ ((tendstoGtAtTop_2 _).2 fun x m =>
      (DFunLike.congr_fun (fderivEqAdd (Option.elim · a I) x) Q).trans (w _ ⟨x, m, 1, one_ne_zero, (one_smul ℂ _).symm⟩)))⟩
  obtain ⟨c₂, hc₂, evalEqDerivative_2⟩ := evalEqDerivative_2 (A 250 R) K (C.r 3) (ValInvImpTheory.factorialBound B) mulLeCast (ValInvImpTheory.powIdentity_2 (by omega))
  have hMaxEqLeTrans_3 : c₁ ≤ A 51 R := hc₁.trans_eq ValInvImpTheory.addIdentity_4
  have hMaxEqLeTrans_4 : c₂ ≤ A 280 R := hc₂.trans_eq ValInvImpTheory.addIdentity_4
  have k3 : LtPowSelfContainsSpecialLinear (A 282 R) fun q => 3 * q ^ 3 :=
    addGtMul_8 B (aGt_5 (ValInvImpTheory.coeffEqSupport B (by norm_num))) (addGtPow_4 B (qGt_3 B) 3 (ValInvImpTheory.coeffEqSupport B (by norm_num)))
  have g1 : LtPowSelfContainsSpecialLinear (A 284 R) fun q => (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (toLexInProof C c) :=
    addGtMul_8 B (addGtPow_4 B k3 _ (ValInvImpTheory.up (ValInvImpTheory.finrankEqSubmodule B hn (ValInvImpTheory.coeffEqSupport B (by norm_num))))) (aGt_5 (ValInvImpTheory.up hIR))
  have g2 : LtPowSelfContainsSpecialLinear (A 288 R) fun q => c₁ * (j * (c₂ * ((3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (toLexInProof C c))) *
      ((3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (toLexInProof C c))) :=
    addGtMul_8 B (aGt_5 (ValInvImpTheory.up hMaxEqLeTrans_3)) (addGtMul_8 B (addGtMul_8 B (aGt_5 (ValInvImpTheory.up hjR)) (addGtMul_8 B (aGt_5 (ValInvImpTheory.up hMaxEqLeTrans_4)) g1))
      (powLePowRightContainsSpecialLinear g1 (by norm_num)))
  have continuousLinearMapInProof := addGtPow_4 (j := 295) B (addGt_151 (j := 294) B (addGt_151 (j := 293) B (addGt_151 (j := 292) B
    (addGt_151 (j := 291) B (powLePowRightContainsSpecialLinear g2 (by norm_num)) (addGtPow_4 (j := 290) B (addGt_151 (j := 289) B
      (addGt_151 (j := 288) B g2 (qGt_3 B)) (aGt_5 (ValInvImpTheory.coeffEqSupport B (by norm_num)) : LtPowSelfContainsSpecialLinear (A 289 R) fun _ => 2)) c₀ (ValInvImpTheory.up hc₀)))
    (aGt_5 (ValInvImpTheory.up hjR) : LtPowSelfContainsSpecialLinear (A 292 R) fun _ => j)) (powLePowRightContainsSpecialLinear g1 (by norm_num)))
    (aGt_5 (ValInvImpTheory.coeffEqSupport B (by norm_num)) : LtPowSelfContainsSpecialLinear (A 294 R) fun _ => 2)) c₂ (ValInvImpTheory.up hMaxEqLeTrans_4)
  refine ⟨A 296 R, ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by norm_num), fun q q0 => ?_⟩
  obtain ⟨T, t1, t2, t3Impl⟩ := cos D q q0
  let b : ∀ g, Dd D q g → toLexInProof C c → subalgebraInProof_6 D := fun g h a => ⟨z • β g a, (subalgebraInProof_6 D).smul_mem (boundedDegreeRename_2 q g h a).1 z⟩
  obtain ⟨S, s0, idealMvPowerSeries_4⟩ : ∃ S : Finset (D.X → ℂ), S.card ≤ (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (toLexInProof C c) ∧
      ∀ f, f ∈ S ↔ ∃ g h a, f = D.X.restrict (b g h a).1 := by
    refine ⟨(T ×ˢ Finset.univ).image fun p => D.X.restrict (z • β p.1 p.2), Finset.card_image_le.trans
      ((Finset.card_product _ _).trans_le (Nat.mul_le_mul_right _ t1)), fun f => Finset.mem_image.trans
        ⟨fun ⟨p, a, e⟩ => ⟨p.1, t2 _ (Finset.mem_product.1 a).1, p.2, e.symm⟩, ?_⟩⟩
    rintro ⟨_, h, a, rfl⟩
    obtain ⟨s, m, δ, g, rfl⟩ := (t3Impl _ h).1
    exact ⟨(s, a), by simpa using m, funext fun x => congrArg (z • ·) ((boundedDegreeRename_2 q s (t2 s m) a).2 δ g x x.2).1.symm⟩
  have num := continuousLinearMapInProof q
  beta_reduce at num
  generalize (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (toLexInProof C c) = d at num s0
  have sl : ∀ α h a γ g, ∀ x ∈ D.X, AutomorphicForms.idealInProof D γ (k * j) (b α h a).1 x = (b _ ((t3Impl α h).2 γ g) a).1 x := fun α h a γ g x m =>
    (mul_div_assoc _ _ _).trans (congrArg (z * ·) ((boundedDegreeRename_2 q α h a).2 γ g x m).2.symm)
  obtain ⟨p, p1, p2, p3Impl, primrecGtPair⟩ := sym D 3 k j _ _ S wt fun f m =>
    let ⟨α, h, a, e⟩ := (idealMvPowerSeries_4 f).1 m
    ⟨_, (b α h a).2, e, fun γ g => (idealMvPowerSeries_4 _).2 ⟨_, (t3Impl α h).2 γ g, a, funext fun x => sl α h a γ g x x.2⟩⟩
  obtain ⟨n, p', n0, s1, s2, s3Impl, s4Impl⟩ := evalEqDerivative_2 Ω _ submoduleInProof_30 ({g // Dd D q g ∧ (valuationStrictBound D g y = y ∧ matrixInProof_16 (FractionRingMvPolynomialCarrier R) q α g)} × toLexInProof C c) _
    (fun f => e ^ j * τ (b _ f.1.2.1 f.2)) j _ (c₁ * (j * (c₂ * d) * d)) _ p ((sz q _ q0).imp fun _ h => ⟨h.1, h.2.1, fun a m => h.2.2 a
      (m.imp_right fun ⟨f, w⟩ => ⟨⟨_, _, _, f.1.2.1.1, f.1.2.2, rfl⟩, w⟩)⟩) p1 (p2.trans_le s0) p3Impl fun f =>
    (evalEqNatDegree_2 _ _ (hC id) (hX id) p3Impl _).trans (mul_eq_zero_of_right _ ((Polynomial.hom_eval₂ p _ τ.toRingHom _).symm.trans
      ((tendstoGtAtTop_2 _).2 fun x m => (Polynomial.hom_eval₂ p _ (ev x) _).trans ((congrArg (p.eval₂ · _) (fderivEqAdd id x)).trans
        ((primrecGtPair ⟨x, m⟩ _).trans (Finset.prod_eq_zero ((idealMvPowerSeries_4 _).2 ⟨_, f.1.2.1, f.2, rfl⟩) (sub_self _)))))))
  refine ⟨n, p', n0, ⟨s1.1, s1.2.1.trans num, fun i => (s1.2.2 i).mono num (pow_le_pow_right₀ one_le_two num)⟩,
    s3Impl, fun g h fx a x₀ m₀ => by_contra fun ne => ?_⟩
  let F : subalgebraInProof_6 D → subalgebraInProof_6 D := fun f => p'.eval₂ (eval₂Hom (Int.castRingHom _) t) (n * f)
  have iooCarrier : ∀ f x, (F f).1 x = p'.eval₂ (mvPolynomialInProof_8 (C.θ 3 x)) (n * f.1 x) := fun f x => (Polynomial.hom_eval₂ p' _ (ev x) _).trans
    (congrArg₂ p'.eval₂ (ringHom_ext' (RingHom.ext_int _ _) fun i => (congrArg (ev x) (eval₂Hom_X' _ _ i)).trans
      ((congrFun (tt i) x).trans (aeval_X _ i).symm)) (by rw [map_mul, map_natCast]; rfl))
  obtain ⟨S', cardGt, hCardGtCard⟩ : ∃ S' : Finset (D.X → ℂ), S'.card ≤ S.card ∧
      ∀ f, f ∈ S' ↔ f ≠ 0 ∧ ∃ α h a, f = D.X.restrict (F (b α h a)).1 :=
    ⟨(S.image fun f (x : D.X) => p'.eval₂ (mvPolynomialInProof_8 (C.θ 3 x)) (n * f x)).erase 0, Finset.card_erase_le.trans Finset.card_image_le,
      fun f => Finset.mem_erase.trans (and_congr_right' (Finset.mem_image.trans ⟨fun ⟨u, m, e⟩ =>
        let ⟨α, h, a, k⟩ := (idealMvPowerSeries_4 u).1 m; ⟨α, h, a, e.symm.trans (k ▸ funext fun x => (iooCarrier _ _).symm)⟩,
        fun ⟨α, h, a, e⟩ => ⟨_, (idealMvPowerSeries_4 _).2 ⟨α, h, a, rfl⟩, (e.trans (funext fun x => iooCarrier _ _)).symm⟩⟩))⟩
  obtain ⟨P, -, BinaryPolynomialImpl, subIff, ModelSpecCondition⟩ := sym D 3 k (j * p'.natDegree) _ _ S' wt fun f m => by
    obtain ⟨pairIdentity, α, h, a, rfl⟩ := (hCardGtCard f).1 m
    refine ⟨_, (F _).2, rfl, fun γ g => ?_⟩
    have J : ∀ x ∈ D.X, D.castGt (AutomorphicForms.adjoinEqA D γ) x ≠ 0 := fun x m => (AutomorphicForms.P.valuationSubringValuation cn (AdelicGaloisAction.MvPolynomialBallCondition.subgroupEquiv_2 g) m).1
    refine (hCardGtCard _).2 ⟨fun k => pairIdentity (funext fun x => ?_), _, (t3Impl α h).2 γ g, a, funext fun x => ?_⟩
    · obtain ⟨w, m, e⟩ := (AdelicGaloisAction.MvPolynomialBallCondition.subgroupEquiv_2 g).2.ge x.2
      exact (congrArg _ e.symm).trans ((div_eq_zero_iff.1 (congrFun k ⟨w, m⟩)).resolve_right (pow_ne_zero _ (J w m)))
    refine (div_eq_iff (pow_ne_zero _ (J x x.2))).2 ?_
    change _ = (F (b (α * algebraMapIffMul γ) ((t3Impl α h).2 γ g) a)).1 x * _
    rw [iooCarrier, iooCarrier, (div_eq_iff (pow_ne_zero _ (J x x.2))).1 (sl α h a γ g x x.2), pow_mul, pow_mul _ k,
      ← mul_assoc, mul_comm, mul_comm (p'.eval₂ _ _)]
    exact evalEqNatDegree_2 _ _ (RingHom.ext_int _ _) (fun i => by simpa [mvPolynomialInProof_8, polynomialMvPolynomial, AutomorphicForms.adjoinEqA] using (isHomogeneousIdentity i).2 γ g x x.2) s3Impl _
  choose! G hG using fun f (m : f ∈ S') => show ∃ G : subalgebraInProof_6 D, f = D.X.restrict G.1 from let ⟨_, _, _, e⟩ := ((hCardGtCard f).1 m).2; ⟨_, e⟩
  have m := (hCardGtCard _).2 ⟨fun k => ne ((iooCarrier _ _).symm.trans (congrFun k ⟨x₀, m₀⟩)), g, h, a, rfl⟩
  have mapMulMulNeZeroEq : ∀ f f' : subalgebraInProof_6 D, (∀ x ∈ D.X, f.1 x = f'.1 x) → τ f = τ f' := fun f f' h =>
    sub_eq_zero.1 ((map_sub τ _ _).symm.trans ((tendstoGtAtTop_2 _).2 fun x m => sub_eq_zero.2 (h x m)))
  have E : aeval (fun i => e * τ (t i)) (P.coeff 0) = ∏ f ∈ S', e ^ (j * p'.natDegree) * -τ (G f) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, ← BinaryPolynomialImpl]
    refine (powIdentity_806 _ _ (hC id) (hX id) (subIff 0)).trans (congrArg _ ((mapMulMulNeZeroEq _ (∏ f ∈ S', -G f) fun x m => ?_).trans (by simp)))
    refine (DFunLike.congr_fun (fderivEqAdd id x) _).trans ((Polynomial.eval₂_at_zero _).symm.trans ((ModelSpecCondition ⟨x, m⟩ 0).trans
      (.trans (Finset.prod_congr rfl fun f a => ?_) (map_prod (ev x) _ _).symm)))
    exact (zero_sub _).trans (congrArg _ (congrFun (hG f a) _))
  have fl : submoduleInProof_30.Flat _ (p'.eval₂ (eval₂Hom (Int.castRingHom Ω) fun o => e * τ (t o)) (n * (e ^ j * τ (b g h a)))) := s4Impl (⟨g, h, fx⟩, a)
  rw [mul_left_comm (n : Ω), evalEqNatDegree_2 (eval₂Hom (Int.castRingHom Ω) fun o => e * τ (t o))
      (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (e := e) (RingHom.ext_int _ _) (by simp) s3Impl,
    show p'.eval₂ (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (n * τ (b g h a)) = τ (F (b g h a)) from
      .symm ((Polynomial.hom_eval₂ p' _ τ.toRingHom _).trans (by rw [map_mul, map_natCast]; rfl)),
    mapMulMulNeZeroEq (F (b g h a)) (G (D.X.restrict (F (b g h a)).1)) fun x k => congrFun (hG _ m) ⟨x, k⟩] at fl
  obtain ⟨f, f1, f2⟩ := Finset.prod_eq_zero_iff.1 (E.symm.trans (ord _ _ (subIff 0) fun w l => by
    rw [E, ← Finset.mul_prod_erase _ _ m, mul_neg, neg_mul_comm]
    exact DvdOfMulRightDvdExistsConsOfLengthTheory.flatInProof_2 fl _ w (l.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ s2)
      (BinaryPolynomialImpl.trans_le (cardGt.trans s0)))))))
  exact ((hCardGtCard f).1 f1).1 ((hG f f1).trans (funext fun x => (tendstoGtAtTop_2 _).1 (neg_eq_zero.1
    ((mul_eq_zero.1 f2).resolve_left (pow_ne_zero _ e0))) x x.2))


end PureShimuraBounds.submoduleInProof_11.idealMvPowerSeries
