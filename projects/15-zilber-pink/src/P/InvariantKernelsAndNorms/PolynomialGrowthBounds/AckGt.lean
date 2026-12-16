import P.PureShimuraBounds.ZariskiClosureBounds.AckLeIterateOfLe
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.IsIntegralElemFinProdFinEquiv
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.SubgroupFiniteIndexCondition
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.PderivNone
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ConVanishingIdeal

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K.matrixInProof_2
open MvPolynomial PureShimura.W PureShimura.W.LtPowSelfAddOneLeExpTheory PureShimura.AlgebraicCoordinates.A PureShimura.InvariantKernel.SubringMvPolynomialCarrier
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {e Δ : ℕ} [IsDomain (subringPadicAlgCl Y 1 z)]

theorem isOfFinOrderLeSpan (hd : TotalDegreeTopCondition Y 1 z e Δ) : ∃ a : Option (Fin (e + 1)) × κ → ℂ, nonUnitalSubalgebra Y z a := by
  classical
  obtain ⟨M, -, m⟩ := proj (τ := Fin (e + 1)) (fun i => polynomialMvPolynomial_6 Y 1 z (X i)) ((e + 1) * (Δ * (e + 1) ^ e)) (fun M i => by
    obtain ⟨F, pairIdentity, f1, -, f2⟩ := countImpl hd 1 (fun o => o.elim (X i) (natDegreeEqQ M X)) fun o =>
      o.rec (isHomogeneous_X ℂ i) (isWeightedHomogeneous_2 1 M X (isHomogeneous_X ℂ))
    rw [mul_one, show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 from oneIdentity_77] at f1
    have := aevalEqZero_14 (polynomialMvPolynomial_6 Y 1 z) (logHeightFinrank_5.2 f2)
    simp only [toRingHomIdentity_2] at this
    exact ⟨F, pairIdentity, f1, this⟩) Finset.univ
  refine ⟨fun p => p.1.elim 0 fun j => M j p.2, fun T t s => gen T fun i => m T t (fun j => ?_) i (Finset.mem_univ i)⟩
  simpa [natDegreeEqQ, mvPolynomialInProof_9, L] using s j

theorem rangeEqTop (hd : TotalDegreeTopCondition Y 1 z e Δ) {γ : Fin (e + 1) → subringPadicAlgCl Y 1 z} (hγ : AlgebraicIndependent ℂ γ) {R : ℕ} (r1 : 16 ≤ R) (r2 : e + 1 ≤ R)
    (addBound : Δ * (e + 1) ^ e ≤ R) : ∃ δ ≤ Δ * (e + 1) ^ e, ∃ D : MvPolynomial κ ℂ, D.IsHomogeneous δ ∧ polynomialMvPolynomial_6 Y 1 z D ≠ 0 ∧
      ∀ x, (finrankIdentity (polynomialMvPolynomial_6 Y 1 z)).IsIntegralElem x → ∃ (m : ℕ) (c T : Fin m → _), (∀ a, (T a).totalDegree ≤ (ack 5)^[7] R + R ∧
        submonoidInProof_10 (polynomialMvPolynomial_6 Y 1 z) (T a) D) ∧ x = finrankIdentity (polynomialMvPolynomial_6 Y 1 z) (∑ a, T a * c a) / finrankIdentity (polynomialMvPolynomial_6 Y 1 z) D := by
  obtain ⟨a, nn⟩ := isOfFinOrderLeSpan hd
  let _ := (aeval (mvPolynomialInProof_9 Y z a) : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin (e + 1)) ℂ) (subringPadicAlgCl Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  have : FaithfulSMul (MvPolynomial (Fin (e + 1)) ℂ) (subringPadicAlgCl Y 1 z) := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraicIndependentIff_2 _ _ hγ nn 0).1
  have : Algebra.IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) (subringPadicAlgCl Y 1 z) := ⟨nn.int⟩
  have : Algebra.FiniteType ℂ (subringPadicAlgCl Y 1 z) := .of_surjective (polynomialMvPolynomial_6 Y 1 z) surjectiveInProof_7
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ (MvPolynomial (Fin (e + 1)) ℂ) (subringPadicAlgCl Y 1 z)
  have : Module.Finite (MvPolynomial (Fin (e + 1)) ℂ) (subringPadicAlgCl Y 1 z) := Algebra.IsIntegral.finite
  obtain ⟨b, hb⟩ := detIdentity_2 (P := MvPolynomial (Fin (e + 1)) ℂ) (fun i => polynomialMvPolynomial_6 Y 1 z (X i)) fun T hT => gen (T.restrictScalars ℂ) hT
  obtain ⟨-, n, n1, H, finsuppAntidiagIffDegree, natDegreeBound⟩ := aevalEquivEqMinpoly hd _ hγ 1 (L (opMvPolynomial a b)) (fun o => by rw [oneIdentity_77]; exact isHomogeneousInProof_11 _ o) nn
  have tr : ∀ H, (optionEquivLeft ℂ _ H).aeval (polynomialMvPolynomial_6 Y 1 z (L (opMvPolynomial a b) none)) = polynomialMvPolynomial_6 Y 1 z (aeval (L (opMvPolynomial a b)) H) := fun H => by
    refine (opt _ _ H).trans ?_
    rw [comp_aeval_apply]
    exact congrArg (aeval · H) (funext fun o => by cases o <;> rfl)
  have hb := hb (polynomialMvPolynomial_6 Y 1 z (L (opMvPolynomial a b) none)) (by
    simp only [L, map_sum, algebraMap_smul, ← smul_eq_C_mul, map_smul]
    rfl) (finrankIdentity (polynomialMvPolynomial_6 Y 1 z) (L (opMvPolynomial a b) none)) rfl
  have valuationEqOne_8 := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin (e + 1)) ℂ) (polynomialMvPolynomial_6 Y 1 z (L (opMvPolynomial a b) none))
  have ir := minpoly.irreducible valuationEqOne_8
  have z0 := (tr H).trans ((natDegreeBound H).2 dvd_rfl)
  rw [Polynomial.eq_of_monic_of_associated (minpoly.monic valuationEqOne_8) finsuppAntidiagIffDegree.mon (associated_of_dvd_dvd (minpoly.isIntegrallyClosed_dvd valuationEqOne_8 z0) (by
    obtain ⟨F, hF⟩ := (optionEquivLeft ℂ _).surjective (minpoly (MvPolynomial (Fin (e + 1)) ℂ) (polynomialMvPolynomial_6 Y 1 z (L (opMvPolynomial a b) none)))
    rw [← hF]
    exact map_dvd _ ((natDegreeBound F).1 (by rw [← tr, hF, minpoly.aeval]))))] at hb ir
  have t2 : ∀ H, (optionEquivLeft ℂ _ H).aeval (finrankIdentity (polynomialMvPolynomial_6 Y 1 z) (L (opMvPolynomial a b) none)) = finrankIdentity (polynomialMvPolynomial_6 Y 1 z) (aeval (L (opMvPolynomial a b)) H) := fun H =>
    (Polynomial.aeval_algebraMap_apply _ _ _).trans (congrArg _ (tr H))
  have fa : ∀ g, finrankIdentity (polynomialMvPolynomial_6 Y 1 z) (aeval (fun j => L a (some j)) g) = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) _ g := fun g =>
    (congrArg (algebraMap (subringPadicAlgCl Y 1 z) _) (comp_aeval_apply _ (polynomialMvPolynomial_6 Y 1 z) g)).trans (IsScalarTower.algebraMap_apply _ (subringPadicAlgCl Y 1 z) _ g).symm
  have no := gMemSubmodule_2 (b := (ack 5)^[7] R) (finrankIdentity (polynomialMvPolynomial_6 Y 1 z) (L (opMvPolynomial a b) none)) _ r1 (by simpa using r2) (FaithfulSMul.algebraMap_injective _ _)
    finsuppAntidiagIffDegree.mon ir (by rw [finsuppAntidiagIffDegree.deg]; omega) (fun i => (finsuppAntidiagIffDegree.co i).totalDegree_le.trans (by omega)) ((t2 H).trans (finrankIdentity_16.2 ((natDegreeBound H).2 dvd_rfl))) le_rfl
  rw [← optionEquivLeftIdentity, t2] at hb no
  refine ⟨n - 1, by omega, _, aevalIsHomogeneous (opMvPolynomial a b) (IsHomogeneous.pderiv (i := none) (φ := H) (by
    simpa only [oneIdentity_77, mul_one, IsHomogeneous] using finsuppAntidiagIffDegree.hom)), fun e0 => ?_, fun x ⟨p, p1, p2⟩ => ?_⟩
  · have h1 := map_dvd (optionEquivLeft ℂ _) ((natDegreeBound _).1 e0)
    have h2 := (finsuppAntidiagIffDegree.deg ▸ finsuppAntidiagIffDegree.pos).ne'
    rw [optionEquivLeftIdentity] at h1
    exact h2 (Polynomial.derivative_eq_zero.1 (Polynomial.eq_zero_of_dvd_of_natDegree_lt h1 (Polynomial.natDegree_derivative_lt h2)))
  have hx : IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) x := isIntegral_trans (A := subringPadicAlgCl Y 1 z) x
    ⟨p.map (polynomialMvPolynomial_6 Y 1 z).toRingHom, p1.map _, (Polynomial.eval₂_map _ _ _).trans p2⟩
  obtain ⟨g, rfl⟩ := hb x hx
  obtain ⟨m, c, w, rfl⟩ := Submodule.mem_span_set'.1 (no g hx)
  refine ⟨m, fun t => aeval (fun j => L a (some j)) (c t), fun t => ∑ i, aeval (fun j => L a (some j)) ((w t).1 i) *
    L (opMvPolynomial a b) none ^ (i : ℕ), fun t => ⟨totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (add_le_add
      ((aevalLeTotalDegree_2 (fun j => isHomogeneousInProof_11 a _) _).trans ((w t).2.2 i)) (((isHomogeneousInProof_11 _ _).pow _).totalDegree_le.trans ?_)), ?_⟩, congrArg (· / _) ?_⟩
  · have := i.2.trans_eq finsuppAntidiagIffDegree.deg
    omega
  · obtain ⟨q, q1Impl, q2Impl⟩ := (w t).2.1
    refine ⟨q.map (aeval fun j => L a (some j)).toRingHom, q1Impl.map _, ?_⟩
    rw [Polynomial.eval₂_map, show RingHom.comp _ _ = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) _ from RingHom.ext fa]
    simpa only [map_sum, map_mul, map_pow, fa, Algebra.smul_def] using q2Impl
  · simp only [map_sum, map_mul, map_pow, fa, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Algebra.smul_def, map_mul]; ring

theorem ackGt_34 : SubgroupFiniteIndexCondition fun e Δ => (ack 5)^[8] (Δ * (e + 1) ^ e + e + 16) := by
  intro e Δ A κ _ Y z vanishingIdealEqIdeal hd ⟨M, ind⟩
  have : IsDomain (subringPadicAlgCl Y 1 z) := isDomainInProof vanishingIdealEqIdeal (by_contra fun hn => one_ne_zero (ind 0 1 (isHomogeneous_one _ _) fun y hy => absurd ⟨y, hy⟩ hn))
  obtain ⟨δ, naturalInProof_38, D, d, d0, h⟩ := rangeEqTop (Y := Y) (z := z) (R := Δ * (e + 1) ^ e + e + 16) hd ((aEqZero_3 (g := L fun p => M p.1 p.2) (isHomogeneousInProof_11 _)).2 (by
    simp only [evalIdentity_88]; exact ind)) (by omega) (by omega) (by omega)
  have zc : ∀ y ∈ Y, ∀ l : ℂ, l • z y ∈ ZcImpl Y 1 z := fun y m l P hP => hP _ ⟨y, m, l, by simp [funext_iff]⟩
  refine ⟨δ, D, naturalInProof_38, d, by simpa using mt (evalIff_11 d).2 d0, fun k f i P Q ⟨H, h1, h2, h3⟩ hP hQ ⟨y₀, m₀, q₀⟩ hf => ?_⟩
  have q0 : polynomialMvPolynomial_6 Y 1 z Q ≠ 0 := fun c => q₀ ((evalIff_11 hQ).1 c y₀ m₀)
  obtain ⟨m, j, c, T, t1, t2⟩ := mvPolynomialEqZero_37 (fun P => evalIff_20) torsionPointsEq d d0 h hP hQ q0 ((submonoidIffPolynomial q0).2 ⟨H, h1, evalIff_5.2 (by
    rintro _ ⟨y, hy, l, rfl⟩
    rw [show (fun o => l ^ (1 : κ → ℕ) o * z y o) = l • z y by simp [funext_iff], ← Polynomial.eval₂_at_apply,
      show eval (l • z y) P = eval (l • z y) Q * (l ^ k * f y) by rw [mvPolynomialIdentity_11 hP, mvPolynomialIdentity_11 hQ, ← hf y hy]; ring]
    exact Polynomial.scaleRoots_eval₂_eq_zero _ ((MonicScaleRootsIffCoeffScaleRootsTheory.evalEqNatDegree (RingHom.id ℂ) (fun m => (h2 m).1) l (f y) (z y)).trans
      (mul_eq_zero_of_right _ (h3 y hy))))⟩)
  refine ⟨m, j, c, T, fun a => ?_, fun y hy q => mul_right_cancel₀ q ?_⟩
  · obtain ⟨a1, a2, a3, a4Impl, ackBound_2⟩ := t1 a
    obtain ⟨G, g1, g2⟩ := (submonoidIffPolynomial d0).1 ackBound_2
    refine ⟨a1.trans ?_, a2, a3, a4Impl, PureShimura.FixedLocusForms.ModCastBetaReduceTheory.hint g1 fun y hy l analyticAtInProof => ?_⟩
    · have : _ ≤ _ := Function.id_le_iterate_of_id_le (f := ack 5) (fun n => (lt_ack_right 5 n).le) 7 (Δ * (e + 1) ^ e + e + 16)
      exact ((Nat.add_le_add_left this _).trans ((two_mul _).ge.trans (Nat.le_add_right _ 3))).trans
        ((ackBound_6 2 _).2.trans (Function.iterate_succ_apply' _ 7 _).ge)
    · have := (scaleRootsIffEval (eval (l • z y)) G (T a) D (by rw [mvPolynomialIdentity_11 d]; exact mul_ne_zero (pow_ne_zero _ analyticAtInProof) hy.2)).1
        (evalIff_20.1 g2 _ (zc y hy.1 l))
      rwa [mvPolynomialIdentity_11 d, mvPolynomialIdentity_11 a4Impl, pow_add, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ analyticAtInProof), mul_div_assoc] at this
  · have := evalIff_20.1 t2 _ (zc y hy 1)
    simp only [one_smul, map_sub, map_mul, map_sum, ← hf y hy] at this
    linear_combination this

end PureShimuraBounds.K.matrixInProof_2
