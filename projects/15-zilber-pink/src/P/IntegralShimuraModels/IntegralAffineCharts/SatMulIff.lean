import P.IntegralShimuraModels.IntegralAffineCharts.CfSat
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.ToIsHausdorffIsRegularTheory
open NumberField PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData
open MvPolynomial hiding constantCoeff
open Subring (inclusion)
open Ideal (span mem_span_singleton)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {l N p : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} {v : valuationSubringInProof p} {y : MatrixMvPolynomialCondition D.n ℝ}
  {i : Fin (C.r 3)} {j : Fin W.n} {κ : 𝓞 K →+* v.V}

theorem isUnitIff {h} : subfieldInProof_2 v C h y ↔ ∃ i, ∃ c : HasDerivAtCondition v C i y, IsUnit (eval (fun l => (⟨_, c.2.2.1 l⟩ : v.V)) h) := exists_congr fun i =>
  exists_prop.symm.trans (exists_congr fun c => by
    rw [v.V.valuation_eq_one_iff, ← aeval_eq_eval]
    exact (congrArg (v.V.valuation · = 1) (aeval_algebraMap_apply ℂ (fun l => (⟨_, c.2.2.1 l⟩ : v.V)) h)).to_iff)
theorem symGt (c : HasDerivAtCondition v C i y) : (⟨_, c.2.2.1 i⟩ : v.V) = 1 := Subtype.ext (div_self c.2.1)
variable (A : W.FinFiniteDimensionalAlgebraicData H N)
include A
theorem depIdentity_18 (k : ∀ a, (κ a : ℂ) = (a : K)) (c : HasDerivAtCondition v C i y) (G) :
    W.subringInProof_10 y (eval₂ W.κ (W.f i) G) (eval₂ κ (fun l => ⟨_, c.2.2.1 l⟩) G : v.V) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C, k]; exact A.lamBound_11 c.1 a
  | add _ _ a b => rw [eval₂_add, eval₂_add]; exact a.add b
  | mul_X _ l a => rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; exact a.mul (A.subringInProof_66 c.1 c.2.1 l)
theorem vEqZero (b : W.S j) : ∃ (d : ℕ) (G : MvPolynomial _ (𝓞 K)) (u : W.S j), IsUnit u ∧ (G * W.U j).IsHomogeneous d ∧
    (u * b).1 = eval₂ W.κ (W.f (W.i j)) (G * W.U j) := by
  have n : (N : W.F) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have n' := (A.gen j).2.1
  have m : W.h (W.i j) j 1 ∈ (eval₂Hom W.κ (W.f (W.i j))).range := ⟨W.U j, rfl⟩
  obtain ⟨k, G, e⟩ := (A.setoidBound (S := subringInProof_25 _ _ (mul_mem (natCast_mem _ N) m))).2 ⟨⟨fun a => sLeSubring _ ⟨.C a, eval₂_C _ _ _⟩,
    fun l => sLeSubring _ ⟨X l, eval₂_X _ _ _⟩⟩, ⟨1, by rwa [pow_one, mul_comm, inv_mul_cancel_left₀ n]⟩,
    1, by rw [pow_one, mul_inv_cancel_right₀ n']; exact natCast_mem _ N⟩ b.2
  obtain ⟨d, G', g, e'⟩ := evalDistinct_2 W.κ (W.f (W.i j)) (i := W.i j) (div_self (A.valueNeZero_12 j)) G
  obtain ⟨d', g'⟩ := (A.gen j).2.2.1
  obtain ⟨-, u, u'⟩ := (A.setoidBound (j := j)).1 le_rfl
  have w := IsUnit.of_mul_eq_one (a := (⟨_, A.evalBoundValuationSubringMem j⟩ : W.S j)) ⟨_, u'⟩ (Subtype.ext (mul_inv_cancel₀ n'))
  refine ⟨_, G', _, w.mul (((IsUnit.of_mul_eq_one (a := (N : W.S j)) ⟨_, u⟩ (Subtype.ext (mul_inv_cancel₀ n))).mul w).pow k), g.mul g', ?_⟩
  rw [eval₂_mul, mul_comm (eval₂ _ _ G'), show eval₂ _ _ G' = _ from e'.trans e, mul_assoc]
  rfl
variable [Fact p.Prime] (P : W.PrimeSubgroupEquivEtaleLamToData N v)
include P
theorem evalDistinct (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (evalEqFderiv : SubringCharZeroCondition) (mapDomainEqDegree : StdHomogeneousCondition) (sat : IsAlgClosedIntermediateField) {r m₀ c} (de : OverValuationCondition_2 v C r m₀ c ⊤) : ∀ a ∈ W.etaleCoordinates_2 v 3, ∀ i f, OverSpecOpensData a i f →
    ∀ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) ℤ), h.IsHomogeneous k → (∃ y, subfieldInProof_2 v C (h.map (Int.castRingHom _)) y) →
      ¬ (p : a.R) ∣ aeval f h := by
  rintro a ⟨R, _, δ, ι, h⟩ i f cf k Q hQ ⟨y₀, u₀⟩ natDegreeBound
  have ev : ∀ {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) x c x', (∀ l, g (x l) = c * x' l) → g (aeval x Q) = c ^ k * aeval x' Q :=
    fun g x c x' e => (DFunLike.congr_fun (comp_aeval x g.toIntAlgHom) Q).trans ((congrArg (aeval · Q) (funext e)).trans (hscImpl hQ _ c x'))
  obtain ⟨q, hq⟩ := h.cp.2.2.2 _ ((ev (ι.comp δ.φ) _ _ _ (co A P sat h cf)).symm ▸ natDegreeBound.mul_left _ : _ ∣ (ι.comp δ.φ) _)
  have pr := (Ideal.Quotient.isDomain_iff_prime _).1 δ.grImpl.2.2
  obtain ⟨b, b1Impl, b2Impl⟩ := (evalEqFderiv _ Unit (fun _ => R) (fun _ => δ.φ) fun _ => etaleLam A mvPolynomialEval_4 δ).1 () 1 _ pr pr.one_notMem
  obtain ⟨x, y₁, t, u⟩ := (mapDomainEqDegree _ _ _ _ W _ H N A p v P _ R δ).2.2.2 R (.id R) δ.grImpl _ (mt mem_span_singleton.2 b1Impl)
  replace t : W.Pt y₁ (comapIffValuation_3 v (x.comp δ.φ)) := t.finrankBound δ.mulMemToSubmodule.le
  obtain ⟨d, G, w, w1Impl, w2Impl, submoduleExpSym⟩ := vEqZero A b
  have submatrixEqMul : ∀ a, (((x.comp δ.φ).comp (mvPolynomialInProof A _) a : v.V) : ℂ) = (a : K) := fun a => (t _).toPIdentity (A.lamBound_11 t.zModIff a)
  generalize (x.comp δ.φ).comp (mvPolynomialInProof A _) = κ at submatrixEqMul
  have polynomialMvPolynomial_3 : ∀ y (ε : W.S δ.j →+* v.V) (t : W.Pt y (comapIffValuation_3 v ε)), ε (w * b) = eval₂ κ (fun l => ⟨_, (A.subMemSubmodule t).2.2.1 l⟩) (G * W.U δ.j) :=
    fun y ε t => Subtype.ext ((t _).toPIdentity (submoduleExpSym ▸ depIdentity_18 A submatrixEqMul (A.subMemSubmodule t) _))
  obtain ⟨i₀, c₀, u₀⟩ := isUnitIff.1 u₀
  obtain ⟨_, α, -, -, -, -, u'⟩ := de (k + d) _ _ ((hQ.map _).mul (isHomogeneous_X_pow i₀ d)) ((isHomogeneous_X_pow (W.i δ.j) k).mul (w2Impl.map κ))
    ⟨y₀, ⟨c₀.1, L.yMemSubmodule⟩, isUnitIff.2 ⟨i₀, c₀, by rwa [map_mul, map_pow, eval_X, symGt c₀, one_pow, mul_one]⟩⟩
    ⟨y₁, ⟨t.zModIff, L.yMemSubmodule⟩, isUnitIff.2 ⟨_, A.subMemSubmodule t, by
      rw [map_mul, map_pow, eval_X, symGt (A.subMemSubmodule t), one_pow, one_mul, eval_map, ← polynomialMvPolynomial_3 _ _ t, map_mul]
      exact (w1Impl.map _).mul u⟩⟩
  obtain ⟨i₂, c₂, u'⟩ := isUnitIff.1 u'
  rw [map_mul, map_mul, map_mul, eval_map, eval_map, IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.mul_iff] at u'
  obtain ⟨⟨u1, -⟩, -, primrecGtUnpair⟩ := u'
  have lieLeNorm : ∀ a (z : v.V), IsUnit z → W.subringInProof_10 (algebraicIndependentEqZero α c) a z → a⁻¹ ∈ W.subringInProof_34 (algebraicIndependentEqZero α c) v.V.toSubring := fun a z u e => (subringIff_4 c₂.1).2
    ⟨_, map_units_inv v.V.subtype u.unit ▸ u.unit⁻¹.1.2, A.fderivIdentity e (u.map v.V.subtype).ne_zero⟩
  obtain ⟨ε, t'⟩ := existsOneMemInclusion v fun _ m => (subringIff_4 c₂.1).1 (A.sBound_8 botLtIdentity ((A.reg _ c₂.1 _).1 c₂.2.1).1
    (fun a => (subringIff_4 c₂.1).2 ⟨_, (κ a).2, (submatrixEqMul a).symm ▸ A.lamBound_11 c₂.1 a⟩) (lieLeNorm _ N (map_natCast (x.comp δ.φ) N ▸ (IsUnit.of_mul_eq_one
      ⟨_, (A.setoidBound.1 le_rfl).2.1⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))).map _) (subringInProof_165 c₂.1 N))
    (fun l => (subringIff_4 c₂.1).2 ⟨_, c₂.2.2.1 l, A.subringInProof_66 c₂.1 c₂.2.1 l⟩)
    (lieLeNorm _ _ (isUnit_of_mul_isUnit_right (eval₂_mul κ _ ▸ primrecGtUnpair)) (depIdentity_18 A submatrixEqMul c₂ _)) (A.sIdentity_18.ge m))
  have c₃ := A.subMemSubmodule t'
  have sc : ∀ l, (⟨_, c₃.2.2.1 l⟩ : v.V) = ⟨_, c₃.2.2.1 i₂⟩ * ⟨_, c₂.2.2.1 l⟩ := fun l =>
    Subtype.ext ((mul_comm _ _).trans (div_mul_div_cancel₀ c₂.2.1)).symm
  have isUnitComap := IsUnit.of_mul_eq_one _ ((sc _).symm.trans (symGt c₃))
  let ρ := (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField v.V))).comp (IsLocalRing.residue v.V)
  have ub : IsUnit (ε (w * b)) := by rw [polynomialMvPolynomial_3 _ ε t', funext sc, hscImpl w2Impl]; exact (isUnitComap.pow d).mul primrecGtUnpair
  obtain ⟨z, e, -⟩ := b2Impl _ (ρ.comp ε) ((isUnit_of_mul_isUnit_right (map_mul ε w b ▸ ub)).map ρ).ne_zero
  refine (((isUnitComap.pow k).mul u1).map ρ).ne_zero ((congrArg ρ (ev ε (pairIdentity A _) _ _ fun l => (Subtype.ext ((t' _).toPIdentity
    (A.subringInProof_66 c₃.1 c₃.2.1 l))).trans (sc l))).symm.trans ((DFunLike.congr_fun e _).symm.trans ((congrArg z hq).trans ?_)))
  rw [map_mul, map_natCast, ← map_natCast ρ, RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff _).2 ((v.V.valuation_lt_one_iff _).2
    (by simpa using v.lt)), map_zero, zero_mul]
omit A P

open MvPowerSeries (constantCoeff) in
theorem mkHu (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (tendstoGtCompletion : AddSubmonoidProjCondition) (evalEqFderiv : SubringCharZeroCondition) (mapDomainEqDegree : StdHomogeneousCondition) (sat : IsAlgClosedIntermediateField) : CardMvPolynomialCondition := fun D C s K W _ H N A p _ v P T o m e r m₀ c prodEqZero injectiveIdentity de integrableGt =>
  ⟨evalDistinct A P mvPolynomialEval_4 evalEqFderiv mapDomainEqDegree sat de, by
  rintro a ⟨R, _, δ, ι, h⟩ i f cf x y E I τ on addBound_2
  obtain ⟨τ', t1, t2⟩ := prodEqZero y τ addBound_2.2.2.1
  have t : W.Pt (o.pr y) (comapIffValuation_3 v ((x.comp ι).comp δ.φ)) := ((h.on _ _ _).1 on).1.finrankBound δ.mulMemToSubmodule.le
  let μ := MvPowerSeries.map (σ := Fin (T.n + 1)) v.V.subtype
  let θ := τ'.comp (inclusion t.le)
  have cc : ∀ a, constantCoeff (θ a) = x (ι (δ.φ a)) := fun a => (t1 _).trans (t a).2.2
  have subringInProof_8 : ∀ l, θ (pairIdentity A _ l) * τ (m.z (e (W.i δ.j))) = τ (m.z (e l)) := fun l =>
    ((t2 _ (A.subMemSubmodule t).2.1).2 1 l (inclusion t.le (pairIdentity A _ l)) (by rw [map_one]; rfl)).trans (by simp)
  have coeffIffRange : ∀ l, τ (m.z l) ∈ μ.range := fun l => ⟨fun d => ⟨_, integrableGt y I τ addBound_2 l d⟩, rfl⟩
  obtain ⟨⟨toSubmoduleInProof, χ, m1, prodEqMul⟩, -, algebraMapIdentity_3, -⟩ := addBound_2
  obtain ⟨l₀, maxLeMaxRightMap⟩ := Finsupp.support_nonempty_iff.2 fun z : χ = 0 => m.hDegreeEqE.1.ne' ((m.hDegreeEqE.2 χ m1).symm.trans (z ▸ map_zero _))
  obtain ⟨l₀, rfl⟩ := injectiveIdentity l₀
  have u : IsUnit (∏ i ∈ χ.support, (⟨_, toSubmoduleInProof i⟩ : v.V) ^ χ i) := (v.V.valuation_eq_one_iff _).2 (by simpa [GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero, Finsupp.prod] using prodEqMul)
  replace u := (isUnit_pow_iff (Finsupp.mem_support_iff.1 maxLeMaxRightMap)).1 (IsUnit.prod_iff.1 u _ maxLeMaxRightMap)
  rw [show (⟨_, toSubmoduleInProof (e l₀)⟩ : v.V) = x (ι (δ.φ (pairIdentity A _ l₀))) * ⟨_, toSubmoduleInProof _⟩ from Subtype.ext ((algebraMapIdentity_3 _).symm.trans
    ((congrArg constantCoeff (subringInProof_8 l₀)).symm.trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) (cc _) (algebraMapIdentity_3 _)))))] at u
  obtain ⟨w, hw⟩ := (isUnit_of_mul_isUnit_right u).exists_left_inv
  let Y := (μ.range.comap θ).map (W.S δ.j).subtype
  have k1Impl : ∀ a, W.κ a ∈ Y := fun a => ⟨mvPolynomialInProof A _ a, ⟨.C _, (MvPowerSeries.map_C _ _).trans ((congrArg _ (cc _).symm).trans
    (constantCoeffEqF (isIntegralInProof_50 (θ.comp (mvPolynomialInProof A _)) (RingOfIntegers.isIntegral a))))⟩, rfl⟩
  have k2Impl : ∀ l, W.f (W.i δ.j) l ∈ Y := fun l => ⟨pairIdentity A _ l, gMemRange Subtype.val_injective (coeffIffRange _) w
    ((algebraMapIdentity_3 _).symm ▸ congrArg Subtype.val hw) ((subringInProof_8 l).symm ▸ coeffIffRange _), rfl⟩
  have k3 : ∀ a ∈ Y, a ≠ 0 → a⁻¹ ∈ W.S δ.j → a⁻¹ ∈ Y := by
    rintro _ ⟨a, u, rfl⟩ n k
    have q : θ ⟨_, k⟩ * θ a = 1 := (map_mul _ _ _).symm.trans ((congrArg θ (Subtype.ext (inv_mul_cancel₀ n))).trans (map_one θ))
    exact ⟨⟨_, k⟩, gMemRange Subtype.val_injective u _ (cc _ ▸ (map_mul _ _ _).symm.trans ((congrArg constantCoeff q).trans (map_one _)))
      (q.symm ▸ one_mem _), rfl⟩
  obtain ⟨-, u1, primrecGtUnpair⟩ := (A.setoidBound (j := δ.j)).1 le_rfl
  obtain ⟨ε, q⟩ := famEqConstantCoeff μ (fun _ _ e => MvPowerSeries.ext fun d => Subtype.ext (congrFun e d)) θ fun a => by
    obtain ⟨b, u, e⟩ := A.setoidBound.2 ⟨⟨k1Impl, k2Impl⟩, k3 _ (natCast_mem _ N) (Nat.cast_ne_zero.2 A.fin.2.2.1.ne') u1,
      k3 _ (evalBoundInProof_2 k1Impl k2Impl _) (A.gen _).2.1 primrecGtUnpair⟩ a.2
    exact (Subtype.ext e : b = a) ▸ u
  obtain ⟨Θ, rfl, e2⟩ := constantCoeffIdentity_11 (etaleLam A mvPolynomialEval_4 δ) ε (x.comp ι) fun a => Subtype.ext ((congrArg constantCoeff (q a)).trans (cc a))
  obtain ⟨Θ, rfl, -⟩ := up tendstoGtCompletion h Θ (by rw [subgroupEquiv_3, ← map_natCast MvPowerSeries.C]; exact PadicFrobenius.MvPowerSeriesSliceCondition.isAdicCompleteIdeal_5 P.pr.2.2.1)
  obtain rfl : constantCoeff.comp Θ = x := (up tendstoGtCompletion h _ P.pr.2.2.1).unique e2 rfl
  have q' : ∀ l, θ (pairIdentity A _ l) = θ (pairIdentity A _ i) * (μ.comp Θ) (f l) := fun l => by
    rw [← q, ← q]; exact (congrArg (μ.comp Θ) (co A P sat h cf l)).trans (map_mul _ _ _)
  exact ⟨μ.comp Θ, fun r => ⟨fun d => (Θ r d).2, rfl⟩, fun j l => by rw [← subringInProof_8 l, ← subringInProof_8 j, q' l, q' j]; ring⟩⟩

end PureShimura.IntegralAffineCharts.ToIsHausdorffIsRegularTheory
