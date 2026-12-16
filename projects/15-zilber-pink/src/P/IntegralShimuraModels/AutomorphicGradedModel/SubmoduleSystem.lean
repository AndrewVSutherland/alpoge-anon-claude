import P.IntegralShimuraModels.EtaleCompletions.ResidueFiniteField

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.R
open PadicEtaleCharts.E IsLocalRing Polynomial
open Ideal.Quotient (mk mk_surjective)

variable {p n : ℕ} {R S B : Type} [CommRing R] [CommRing S] [CommRing B] {t : Fin n → R} {ι : R →+* S} {d : Fin n → Derivation ℤ S S}
theorem fderivEqEval (h : SubmoduleSubalgebraMonoConditionData t) (i : subsemiringDep p ι) (hd : AddSubgroupCondition d (ι ∘ t)) (b : IsHausdorff (I p B) B) {θ : S →+* B} {δ : S →+ B} (l : FrameCondition θ δ) (a : S) :
    δ a = ∑ j, δ (ι (t j)) * θ (d j a) := by
  let D : S →+ B := δ - .mk' (fun a => ∑ j, δ (ι (t j)) * θ (d j a)) (by simp [mul_add, Finset.sum_add_distrib])
  obtain ⟨d0, h0⟩ := (aevalEqPolynomial n R t h).1
  refine sub_eq_zero.1 (valuationBound_4 i.1 b pm D (fun z => (differentialEqAevalAeval h h0 (φ := θ.comp ι) (δ := D.comp ι.toAddMonoidHom) (fun x y => ?_) z).trans ?_) a)
  · simp [D, l _ _, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_sub, mul_comm, mul_left_comm]; ring
  · simp [D, show ∀ i j, d i (ι (t j)) = _ from hd, apply_ite θ]
theorem valueEqZero_1198 (c : subgroupEquiv_3 p S) (δ : Derivation ℤ S S) {q : ℕ} {τ : S} (a : p ∣ q) (e : τ ^ q = τ) : δ τ = 0 := by
  obtain ⟨k, rfl⟩ := a
  have := δ.leibniz_pow τ (p * k)
  rw [e] at this
  exact (mvPolynomialIdentity c (x := 1 - (p * k) • τ ^ (p * k - 1)) (by simp [valuationBound_7 (pm (A := S))])).mul_right_eq_zero.1 (by
    simp at this ⊢; linear_combination this)
theorem zeroLocusGt {V : ValuationSubring ℂ} (hp : p.Prime) (hvImpl : V.valuation p < 1) (v : subgroupEquiv_3 p V) (g : submoduleCompletion p t) (c : RangeIsAlgClosedCondition p S) (i : subsemiringDep p ι)
    (hd : AddSubgroupCondition d (ι ∘ t)) (x : S →+* V) {s : S} (s1 : ∀ j, d j s = 0) (s2 : residue V (x s) = 0) : (p : S) ∣ s := by_contra fun z => by
  obtain ⟨h, -, _⟩ := g
  have := isDomainInProof_2 i
  have := isAlgClosedResidueField_2 (V := V)
  have := isMaximalInProof_2 hp
  let := Ideal.Quotient.field (I p ℤ)
  obtain ⟨f, f1, w, f2⟩ := vanishingIdealIff (evalIffEtale.1 (show Et p (ev (ι ∘ t)) from depEqEval ι t ▸ (idealQuotientMap h).comp i.etaleLam)) (mt matrixIdentity_91.1 z)
  obtain ⟨a, ha⟩ := cardEqAlgebraMap (mk (I p ℤ)) mk_surjective (Int.castRingHom (ResidueField V)) fun r q => zero_dvd_iff.1 (mulIdentity_5 hvImpl ▸ natDegreeBound _ (matrixIdentity_91.1 q))
  refine f1 (MvPolynomial.map_injective a a.injective (MvPolynomial.funext fun u => ?_ : f.map a = MvPolynomial.map a 0) ▸ map_zero _)
  obtain ⟨f, rfl⟩ := MvPolynomial.map_surjective _ (mk_surjective (I := I p ℤ)) f
  obtain ⟨w, rfl⟩ := mk_surjective w
  obtain ⟨w', e⟩ := subIff_22.1 ((evalIdentity_113 f).symm.trans f2)
  choose u' hu using fun j => residue_surjective (u j)
  let P : Fin n → V[X] := fun j => C (x (ι (t j))) + C (u' j - x (ι (t j))) * X
  have k : subgroupEquiv_3 p (PowerSeries V) := isAdicCompleteInProof_3 (.refl _) v
  obtain ⟨θ, t1, t2⟩ := powerSeriesIdentity_41 h (coeToPowerSeries.ringHom.comp (ev P)) (x.comp ι) (gIdentity_13 (by simp [P]))
  obtain ⟨θ, rfl, -⟩ := castSuccEqLast c.1 i k pm θ
  have : θ s = .C (x s) := PowerSeries.derivative.ext ((fderivEqEval h i hd k.toIsHausdorff (θ := θ) (δ := (PowerSeries.derivative (R := V)).toAddMonoidHom.comp
    θ.toAddMonoidHom) (fun a b => by simp [mul_comm]) s).trans (by simp [s1]))
    (DFunLike.congr_fun (fIdentity i.1 v.toIsHausdorff pm (g := PowerSeries.constantCoeff.comp θ) (RingHom.ext t1)) s)
  have e := congrArg (PowerSeries.map (residue V) ∘ θ) (eq_add_of_sub_eq e)
  simp only [Function.comp_apply, map_add, map_mul, this, PowerSeries.map_C, s2, map_natCast, map_zero, zero_mul, add_zero] at e
  rw [← map_natCast PowerSeries.C, mulIdentity_5 hvImpl, map_zero, zero_mul, ← ev, ← depEqEval, show θ ((ι.comp (ev t)) f) = _ from DFunLike.congr_fun t2 f] at e
  rw [MvPolynomial.map_map, ha, MvPolynomial.eval_map, map_zero, map_zero]
  exact (DFunLike.congr_fun (gIdentity_13 (g := ev u) (g' := (evalRingHom 1).comp ((mapRingHom (residue V)).comp (ev P))) (by simp [P, hu])) f).trans
    ((congrArg (eval 1) (coe_eq_zero_iff.1 (polynomial_map_coe.trans e))).trans eval_zero)
theorem submoduleSystem_5 : SubringSubgroupEquivCondition := fun p V n R _ t hp hvImpl v g S A _ _ ι d W j c hd a _ hW => by
  obtain ⟨c, i⟩ := spanIff_2.1 c
  have := g.2.2
  have := isDomainInProof_2 i
  refine ⟨fun ζ => ?_, fun x x' e r l => (isDomainSubalgebra hp g c i).1 V (x.comp (Subring.subtype _)) (x'.comp (Subring.subtype _)) v.toIsHausdorff
    (fun q τ b u => ?_) ⟨r, l⟩⟩
  swap
  · replace u : τ.1 ^ q = τ := congrArg Subtype.val u
    have w := fun x => hW x τ fun _ => valueEqZero_1198 c.2 _ b u
    have k : ∀ x : S →+* V, (⟨_, w x⟩ : W) ^ q = ⟨_, w x⟩ := fun x => Subtype.ext ((map_pow x _ q).symm.trans (congrArg x u))
    exact congrArg Subtype.val (aEqB_42 b (k x) (k x') ((mk (I p A)).comp j) (valuationBound_7 pm) (congrArg (mk _) (e τ τ.2 _ _ rfl rfl)))
  let K : Subring S :=
    { carrier := {r | ∀ i, d i r = 0}, mul_mem' a b i := by simp [a i, b i], one_mem' i := by simp, add_mem' a b i := by simp [a i, b i]
      zero_mem' i := by simp, neg_mem' a i := by simp [a i] }
  obtain ⟨x, -, -, N, l, e⟩ := isUnitEqResidue hp hvImpl g (r := 1) (mt matrixIdentity_91.2 one_ne_zero)
  obtain ⟨x, rfl, -⟩ := castSuccEqLast c.1 i v pm x
  obtain ⟨k1Impl, k2Impl⟩ := evalEqPow hp (depEqEval ι t ▸ (idealQuotientMap g.1).comp i.etaleLam) c K
    (fun r m i => c.1.1.mul_left_eq_zero_iff.1 (by simpa using m i))
    (fun r m => ⟨_, (orderEqLeadingCoeff l).isPrimitive, zeroLocusGt hp hvImpl v g c i hd x (fun i => by simp [show d i r = 0 from m i]) (by
      obtain ⟨z, w, rfl⟩ := i.1 r
      simpa [mulIdentity_5 hvImpl, sub_eq_zero] using e z)⟩) fun q τ b _ u _ => valueEqZero_1198 c.2 _ b u
  let J (y : S →+* V) : K →+* A := j.comp ((y.comp K.subtype).codRestrict W fun r => hW y r r.2)
  obtain ⟨m, f⟩ := k2Impl _ ((mk (I p A)).comp (J x)) (((mk _).comp ζ).comp K.subtype) (valuationBound_7 pm)
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 (valuationBound_7 (pm (A := S)))
  obtain ⟨Φ, b, -⟩ := evalIdentity_39 g.1 (mk (I p S)) mk_surjective ((I p S).mk_ker.symm ▸ c.2) (ev fun i => ι (t i) ^ p ^ m)
    (((iterateFrobenius _ p m).comp (mk _)).comp ι) (gIdentity_13 (by simp [iterateFrobenius_def]))
  obtain ⟨Φ, rfl, -⟩ := castSuccEqLast c.1 i c.2 pm Φ
  replace b := DFunLike.congr_fun (fIdentity i.1 (IsHausdorff.bot _) (valuationBound_7 pm) (g := (mk _).comp Φ) (RingHom.ext b))
  refine ⟨x.comp Φ, fun r m => ⟨_, rfl, k1Impl A (ζ.comp K.subtype) (J (x.comp Φ)) a.toIsHausdorff (fun q τ s u => aEqB_73 a s
    (by rw [← map_pow, u]) (by rw [← map_pow, u]) ((f τ).trans ?_)) ⟨r, m⟩⟩⟩
  replace u : τ.1 ^ q = τ := congrArg Subtype.val u
  rw [← map_pow]
  exact congrArg ((mk _).comp j) (Subtype.ext (congrArg x (aEqB_73 c.2 s (by rw [← map_pow, u]) (by rw [pow_right_comm, u]) (b τ)).symm))

end PureShimura.IntegralAffineCharts.R
