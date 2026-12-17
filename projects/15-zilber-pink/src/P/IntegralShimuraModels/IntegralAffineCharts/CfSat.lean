import P.IntegralShimuraModels.IntegralAffineCharts.UY
import P.IntegralShimuraModels.IntegralAffineCharts.InclusionLeSupLeft
import P.IntegralShimuraModels.IntegralAffineCharts.MvPowerSeriesInclusion

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.ToIsHausdorffIsRegularTheory
open MvPolynomial NumberField PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData
open Subring (inclusion)
open Ideal (span mem_span_singleton)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {l N p M : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} {v : valuationSubringInProof p} {y : MatrixMvPolynomialCondition D.n ℝ}
  {R R' Q Q' B : Type} [CommRing R] [CommRing R'] [CommRing Q] [CommRing Q'] [CommRing B] {δ : W.CardSubMembershipCondition v M R} {δ' : W.CardSubMembershipCondition v M R'}
  {δ₁ : W.CardSubMembershipCondition v M Q} {η : R →+* Q} {η' : R' →+* Q} {S S' : Subring W.F} {i i' : Fin (C.r 3)} {j j' : Fin W.n}

abbrev subringMvPolynomial_3 (δ₁ : W.CardSubMembershipCondition v M Q) (δ' : W.CardSubMembershipCondition v M R') (η' : R' →+* Q) : Prop :=
  W.S δ'.j ≤ δ₁.S ∧ ∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b
theorem totalDegreeIffEval (c : subringMvPolynomial_3 δ₁ δ' η') {x} (t : δ₁.PointOfChartSpecialization x y) : W.Pt y ((comapIffValuation_3 v (x.comp η')).comp δ'.φ) := fun a =>
  (congrArg (comapIffValuation_3 v x) (c.2 a ⟨a, c.1 a.2⟩ rfl)).symm ▸ t ⟨a, c.1 a.2⟩
variable (A : W.FinFiniteDimensionalAlgebraicData H N)
def pairIdentity (j : Fin W.n) (l : Fin (C.r 3)) : W.S j := ⟨_, A.setoidBoundLeRflMem_2 l⟩
def mvPolynomialInProof (j : Fin W.n) : 𝓞 K →+* W.S j := W.κ.codRestrict _ A.setoidBoundLeRflMem
theorem pairEqBase : pairIdentity A j (W.i j) = 1 := Subtype.ext (div_self (A.valueNeZero_12 j))
include A
theorem etaleLam (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (δ : W.CardSubMembershipCondition v M R) : δ.φ.Etale := ((mvPolynomialEval_4 _ _ _ (A.etaleLam δ.j).1).2.2.2.1 R δ.φ).1.1 δ.grImpl.1
theorem detDistinctSubringIdentity (l : W.S j ≤ S) (e : S' = S ⊔ W.S j') {ε : S' →+* ℂ} (t : ∀ a : S', a.1 ∈ S → W.subringInProof_10 y a (ε a)) : W.Pt y ε := fun a => by
  have m := l (A.evalBoundValuationSubringMem j')
  have n := A.detDistinct_2 (j' := j') botLtIdentity (A.valueNeZero_12 j)
  obtain rfl := e.trans (A.subringIdentity_12 l j')
  obtain ⟨k, u⟩ := a.2
  let h : subringInProof_25 S _ m := ⟨_, sLeSubring m m⟩
  have z := pow_ne_zero k ((IsUnit.of_mul_eq_one (a := h) ⟨_, subringMembership_10 m⟩ (Subtype.ext (mul_inv_cancel₀ n))).map ε).ne_zero
  have := A.evalLePow (t (h ^ k * a) u) ((t h m).pow k) z
  rwa [map_mul, map_pow, mul_div_cancel_left₀ _ z, show (h ^ k * a).1 / h.1 ^ k = a from mul_div_cancel_left₀ _ (pow_ne_zero k n)] at this
theorem cenImpl [IsLocalRing B] (χ : S →+* B) (h : ∀ a : S, IsUnit (χ a) → a.1⁻¹ ∈ S) (k : ∀ a, W.κ a ∈ S) (w : ∀ l, W.f i l ∈ S)
    (n : W.ζ 1 i ≠ 0) (u : IsUnit (N : B)) {T} (m : T ∈ C.𝒯 3) (t : ∀ l ∈ T, IsUnit (χ ⟨_, w l⟩)) : ∃ j, W.S j ≤ S := by
  obtain ⟨a, b, c, e⟩ := A.evalEqFderiv T m i n
  have := congrArg χ (Subtype.ext (by simpa [eval₂_mul] using e) : (N : S) ^ a * (∏ l ∈ T, ⟨_, w l⟩) ^ b =
    ∑ j, ⟨_, evalBoundInProof_2 k w (c j)⟩ * ⟨_, evalBoundInProof_2 k w (W.U j)⟩)
  simp only [map_mul, map_pow, map_prod, map_sum, map_natCast] at this
  obtain ⟨j, -, q⟩ := IsLocalRing.exists_of_isUnit_sum (this ▸ (u.pow a).mul ((IsUnit.prod_iff.2 t).pow b))
  exact ⟨j, A.sIdentity_18.ge.trans (A.sBound_8 botLtIdentity n k (h N ((map_natCast χ N).symm ▸ u)) w (h _ (isUnit_of_mul_isUnit_right q)))⟩
theorem isKillingDistinct (hp : p.Prime) (δ : W.CardSubMembershipCondition v M R) {a : 𝓞 K} (h : v.V.valuation (a : K) < 1) : (p : R) ∣ δ.φ (mvPolynomialInProof A _ a) := by
  have := A.fin.1
  have : NumberField K := ⟨⟩
  obtain ⟨x, y, t⟩ := δ.pt
  have := (Ideal.Quotient.isDomain_iff_prime _).1 δ.grImpl.2.2
  refine mem_span_singleton.1 (((Ring.DimensionLEOne.maximalOfPrime (fun z => Nat.cast_ne_zero.2 hp.ne_zero (z.le (x := (p : 𝓞 K)) (by simp)))
    (Ideal.comap_isPrime (δ.φ.comp (mvPolynomialInProof A _)) (span {(p : R)}))).eq_of_le (Ideal.comap_ne_top _ (Ideal.comap_ne_top x
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top)) (Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 ?_))).ge (x := a) ?_)
  · exact (v.V.valuation_lt_one_iff _).2 (by simpa using v.lt)
  · exact (v.V.valuation_lt_one_iff _).2 ((congrArg _ ((t _).toPIdentity (A.lamBound_11 t.zModIff a))).trans_lt h)
variable [Fact p.Prime] {a b : EtaleCoordinates v C s M} {ι : R →+* a.R} {ι' : R' →+* b.R}
omit A in
theorem up (tendstoGtCompletion : AddSubmonoidProjCondition) (h : SrcCompatAevalIffTgtData a δ ι) (f : R →+* B) (c : subgroupEquiv_3 p B) : ∃! f' : a.R →+* B, f'.comp ι = f :=
  ((tendstoGtCompletion p _ R _ Fact.out δ.grImpl).2 a.R ι h.cp).2.2.2.2.1 B f c
omit A in
theorem dualNumber_4 (h : SrcCompatAevalIffTgtData a δ ι) : AddSubgroupCondition a.d (ι ∘ δ.φ ∘ (W.P δ.j).t) := fun i j => (congrArg _ (h.t j).1.symm).trans (a.dt i j)
variable (P : W.PrimeSubgroupEquivEtaleLamToData N v)
include P
theorem co (sat : IsAlgClosedIntermediateField) (h : SrcCompatAevalIffTgtData a δ ι) {f} (c : OverSpecOpensData a i f) (l) : ι (δ.φ (pairIdentity A _ l)) = ι (δ.φ (pairIdentity A _ i)) * f l :=
  ((((sat _ _ _ _ W _ H N A p v P M R δ a ι h).2.2.1 _ fun _ => rfl).2 i f c l).symm.trans (mul_comm _ _))
theorem sMemEval (tendstoGtCompletion : AddSubmonoidProjCondition) (coeffIffRange : IsOfFinAddOrderLinearIndependent) (fb : IdealMvPolynomialCondition_3) (mk : EtaleCoordinatesToRingHomCondition) (pMemIdeal : EtaleCoordinatesOverCondition) (h : SrcCompatAevalIffTgtData a δ ι) (h' : SrcCompatAevalIffTgtData b δ' ι') (m : δ₁.EncPrimrecCondition δ 1 η) (c : subringMvPolynomial_3 δ₁ δ' η')
    {γ} (g : γ ∈ D.subMembership 3) {x} (t : δ₁.PointOfChartSpecialization x y) (t' : δ'.PointOfChartSpecialization (x.comp η') (arithmeticAction γ y)) {ι₁ : Q →+* Q'} (cp : affineHeightIdeal p ι₁) (cbImpl : subgroupEquiv_3 p B)
    {ζ : Q' →+* B} {ξ finiteIndexInProof} (z : (ζ.comp ι₁).comp η = RingHom.comp ξ ι) (z' : (ζ.comp ι₁).comp η' = RingHom.comp finiteIndexInProof ι') :
    ∃ (c : EtaleCoordinates v C s M) (e : Q' ≃+* c.R) (δ₂ : W.CardSubMembershipCondition v M Q), SrcCompatAevalIffTgtData c δ₂ (e.toRingHom.comp ι₁) ∧ δ₂.PointOfChartSpecialization x y ∧ ∃ θ θ' k k', Over c a θ k 1 ∧
      Over c b θ' k' (isAlgebraicIff γ.1) ∧ (ζ.comp e.symm.toRingHom).comp θ = ξ ∧ (ζ.comp e.symm.toRingHom).comp θ' = finiteIndexInProof := by
  have le := sup_le δ₁.mulMemToSubmodule.le c.1
  obtain ⟨δ₂, m', t₂, k⟩ := (fb _ _ _ _ W _ H N A p v P M Q δ₁ M R' δ').2 1 _ η' x y (subMembershipAddIff g) (by simp)
    ⟨fun _ ⟨u, q, e⟩ => c.1 ((A.aIdentity_43 g q).symm.trans e ▸ q), fun a b => ((coeffIffRange _ _ _ _ W _ H N A _ _).2.1 γ g a b).imp (@le _) (@le _)⟩
    (fun a b e => c.2 a b ((A.aIdentity_43 g a.2).symm.trans e)) t ((arithmeticActionMulIdentity γ y).symm ▸ t')
  obtain ⟨d, e, h₂⟩ := mk _ _ _ _ W _ H N A p v P M Q δ₂ Q' ι₁ cp
  obtain ⟨⟨θ, q, -⟩, o⟩ := pMemIdeal _ _ _ _ W _ H N A p v P M Q δ₂ d _ h₂ M R δ a ι η h
  obtain ⟨⟨θ', q', -⟩, o'⟩ := pMemIdeal _ _ _ _ W _ H N A p v P M Q δ₂ d _ h₂ M R' δ' b ι' η' h'
  obtain ⟨u, o⟩ := (o θ q).1 _ (k _ _ _ _ _ m)
  obtain ⟨u', o'⟩ := (o' θ' q').1 _ m'
  exact ⟨d, e, δ₂, h₂, t₂, θ, θ', u, u', o, o', (up tendstoGtCompletion h _ cbImpl).unique (by rw [RingHom.comp_assoc, q, ← RingHom.comp_assoc, eeImpl, z]) rfl,
    (up tendstoGtCompletion h' _ cbImpl).unique (by rw [RingHom.comp_assoc, q', ← RingHom.comp_assoc, eeImpl, z']) rfl⟩
theorem cardBound_65 (tendstoGtCompletion : AddSubmonoidProjCondition) (coeffIffRange : IsOfFinAddOrderLinearIndependent) (fb : IdealMvPolynomialCondition_3) (mk : EtaleCoordinatesToRingHomCondition) (pMemIdeal : EtaleCoordinatesOverCondition) (h : SrcCompatAevalIffTgtData a δ ι) (h' : SrcCompatAevalIffTgtData b δ' ι') (m : δ₁.EncPrimrecCondition δ 1 η) (c : subringMvPolynomial_3 δ₁ δ' η')
    {x} (t : δ₁.PointOfChartSpecialization x y) (t' : δ'.PointOfChartSpecialization (x.comp η') y) (cbImpl : subgroupEquiv_3 p B) {ζ : Q →+* B} {ξ finiteIndexInProof} (z : ζ.comp η = RingHom.comp ξ ι)
    (z' : ζ.comp η' = RingHom.comp finiteIndexInProof ι') : ∃ c ∈ W.etaleCoordinates_2 v M, ∃ θ θ' k k' ζ', Over c a θ k 1 ∧ Over c b θ' k' 1 ∧
      RingHom.comp ζ' θ = ξ ∧ RingHom.comp ζ' θ' = finiteIndexInProof := by
  obtain ⟨⟨Q', _, ι₁, cp⟩, k⟩ := tendstoGtCompletion p _ Q _ Fact.out δ₁.grImpl
  obtain ⟨ζ, rfl, -⟩ := (k Q' ι₁ cp).2.2.2.2.1 B ζ cbImpl
  obtain ⟨c, e, δ₂, h₂, -, θ, θ', k, k', o, o', q⟩ := sMemEval A P tendstoGtCompletion coeffIffRange fb mk pMemIdeal h h' m c (one_mem _) t ((arithmeticActionEqEval y).symm ▸ t') cp cbImpl z z'
  exact ⟨c, ⟨Q, _, δ₂, _, h₂⟩, θ, θ', k, k', _, o, matrixEqOne_5 ▸ o', q⟩
theorem lamIdentity_141 (fb : IdealMvPolynomialCondition_3) (sat : IsAlgClosedIntermediateField) (h : SrcCompatAevalIffTgtData a δ ι) (h' : SrcCompatAevalIffTgtData b δ' ι') {f f'} (c : OverSpecOpensData a i f) (c' : OverSpecOpensData b i' f') (cbImpl : subgroupEquiv_3 p B)
    (dbImpl : IsDomain (B ⧸ span {(p : B)})) {ξ : a.R →+* B} {finiteIndexInProof : b.R →+* B} (e : ∀ l l', ξ (f l) * finiteIndexInProof (f' l') = ξ (f l') * finiteIndexInProof (f' l)) :
    ∃ (Q : Type) (_ : CommRing Q) (δ₁ : W.CardSubMembershipCondition v M Q) (η : R →+* Q) (η' : R' →+* Q) (ζ : Q →+* B), δ₁.EncPrimrecCondition δ 1 η ∧ δ₁.j = δ.j ∧
      δ₁.S = δ.S ⊔ W.S δ'.j ∧ (∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b) ∧ ζ.comp η = ξ.comp ι ∧
        ζ.comp η' = finiteIndexInProof.comp ι' :=
  (fb _ _ _ _ W _ H N A p v P M R δ M R' δ').1 B _ _ _ ((Ideal.Quotient.isDomain_iff_prime _).1 dbImpl) (Ideal.mem_span_singleton_self _)
    (fun a u => by simpa [add_comm] using Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ u) 1) cbImpl.toIsHausdorff
    fun l l' u w u' w' e1 e2 e3Impl e4 => by
      rw [(Subtype.ext e1 : u = pairIdentity A _ l), (Subtype.ext e2 : w = pairIdentity A _ l'), (Subtype.ext e3Impl : u' = pairIdentity A _ l), (Subtype.ext e4 : w' = pairIdentity A _ l'),
        ξ.comp_apply, ξ.comp_apply, finiteIndexInProof.comp_apply, finiteIndexInProof.comp_apply, co A P sat h c l, co A P sat h c l', co A P sat h' c' l,
        co A P sat h' c' l', map_mul, map_mul, map_mul, map_mul, mul_mul_mul_comm, e, mul_mul_mul_comm]
theorem idealEqP (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) (tendstoGtCompletion : AddSubmonoidProjCondition) (submoduleSystem_5 : SubringSubgroupEquivCondition) (pt : SubmoduleCondition_6) (coeffIffRange : IsOfFinAddOrderLinearIndependent) (mapDomainEqDegree : StdHomogeneousCondition) (fb : IdealMvPolynomialCondition_3) (mk : EtaleCoordinatesToRingHomCondition) (pMemIdeal : EtaleCoordinatesOverCondition) (sat : IsAlgClosedIntermediateField) :
    CoprimeSubringCondition (W.etaleCoordinates_2 v) := by
  rintro M - a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ i f i' f' cf cf' B _ W₀ j ξ finiteIndexInProof cbImpl dbImpl hW pr pderivCMul cr
  have hp : p.Prime := Fact.out
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, eSImpl, c, z, z'⟩ := lamIdentity_141 A P fb sat h h' cf cf' cbImpl dbImpl cr
  obtain ⟨Q', _, ι₀, cp⟩ := (tendstoGtCompletion p _ Q _ hp δ₁.grImpl).1
  obtain ⟨c₁, e₁, h₁⟩ := mk _ _ _ _ W _ H N A p v P _ Q δ₁ Q' ι₀ cp
  generalize e₁.toRingHom.comp ι₀ = ι₁ at h₁
  have op := fun (R : Type) [CommRing R] (δ : W.CardSubMembershipCondition v (3 * M) R) (a : EtaleCoordinates v C s (3 * M)) ι (h : SrcCompatAevalIffTgtData a δ ι) =>
    submoduleSystem_5 p v.V _ R _ hp v.lt P.pr.2.2.1 δ.grImpl a.R B ι a.d W₀ j h.cp (dualNumber_4 h) cbImpl dbImpl fun x r c0 => by
      obtain ⟨⟨δ₃, -, -, k⟩, k', -⟩ := mapDomainEqDegree _ _ _ _ W _ H N A p v P _ R δ
      obtain ⟨y, t⟩ := ((mapDomainEqDegree _ _ _ _ W _ H N A p v P _ R δ₃).2.1 (x.comp ι)).1 rfl
      obtain ⟨-, δ', -, t'⟩ := (k' (x.comp ι)).2 y ((k _ _).1 t)
      obtain ⟨a', e, h'⟩ := mk _ _ _ _ W _ H N A p v P _ R δ' a.R ι h.cp
      exact e.symm_apply_apply r ▸ hW a' ⟨R, _, δ', _, h'⟩ (x.comp e.symm.toRingHom) y _ (e r) ((h'.on _ _ _).2 ⟨by rwa [eeImpl], rfl⟩)
        fun i => algebraMapIff_10 aevalEqPolynomial tendstoGtCompletion hp δ.grImpl h.cp (dualNumber_4 h) e.toRingHom a'.tendstoGtCompletion c0 _
  obtain ⟨ζ, rfl, -⟩ := up tendstoGtCompletion h₁ ζ cbImpl
  obtain ⟨x, hx⟩ := (op Q δ₁ c₁ ι₁ h₁).1 ζ
  have key : ∀ (R : Type) [CommRing R] (δ : W.CardSubMembershipCondition v (3 * M) R) (a : EtaleCoordinates v C s (3 * M)) ι, SrcCompatAevalIffTgtData a δ ι → ∀ (η : R →+* Q) ξ,
      (ζ.comp ι₁).comp η = RingHom.comp ξ ι → SubringEtaleCoordinatesCondition a j ξ → ∃ y, δ.PointOfChartSpecialization ((x.comp ι₁).comp η) y := fun R _ δ a ι h η ξ z ⟨x₀, y₀, _, o, q⟩ => by
    obtain ⟨θ, t, -⟩ := up tendstoGtCompletion h (ι₁.comp η) c₁.tendstoGtCompletion
    obtain rfl : ζ.comp θ = ξ := (up tendstoGtCompletion h _ cbImpl).unique ((congrArg ζ.comp t).trans z) rfl
    have := ((tendstoGtCompletion p _ R _ hp δ.grImpl).2 a.R ι h.cp).2.1
    have := x₀.charZero
    have E := (op R δ a ι h).2 x₀ (x.comp θ) fun r al w w' e e' => by
      obtain ⟨u, u1, primrecGtUnpair⟩ := q r fun i => valueEqZero_444 _ al
      obtain ⟨u', v1, v2⟩ := hx (θ r) fun i => algebraMapIff_10 aevalEqPolynomial tendstoGtCompletion hp δ.grImpl h.cp (dualNumber_4 h) θ c₁.tendstoGtCompletion (fun i => valueEqZero_444 _ al) _
      rw [Subtype.ext (e.trans u1.symm), Subtype.ext (e'.trans v1.symm)]
      exact primrecGtUnpair.symm.trans v2
    have o := ((h.on _ _ _).1 o).1
    exact ((pt _ _ _ _ W _ H N A δ.j).2.2 v.V _ δ.S _ δ.mulMemToSubmodule).1 fun b c e => (congrArg Subtype.val ((E _ ((isAlgebraicInProof_18 e).algHom
      (ι.comp δ.lam).toIntAlgHom)).trans (congrArg x (DFunLike.congr_fun t _)))).symm.trans ((o b).toPIdentity (e ▸ A.algebraMapMemSubring o.zModIff c))
  obtain ⟨y, t⟩ := key R δ a ι h η ξ z pr
  obtain ⟨y', t'⟩ := key R' δ' b ι' h' η' finiteIndexInProof z' pderivCMul
  replace t : δ₁.PointOfChartSpecialization (x.comp ι₁) y := detDistinctSubringIdentity A δ.mulMemToSubmodule.le eSImpl fun u k => (m.2.1 ⟨u, k⟩).elim fun _ e =>
    (congrArg (comapIffValuation_3 v (x.comp ι₁)) (e.trans (congrArg δ₁.lam (Subtype.ext (A.aIdentity_42 u.1) : _ = u)))) ▸ t ⟨u, k⟩
  have c : subringMvPolynomial_3 δ₁ δ' η' := ⟨le_sup_right.trans eSImpl.ge, c⟩
  obtain ⟨γ, g, rfl⟩ := (((pt _ _ _ _ W _ H N A δ'.j).2.1 _).2 y y' (totalDegreeIffEval c t)).1 (t'.finrankBound δ'.mulMemToSubmodule.le)
  obtain ⟨d, e, δ₂, h₂, t₂, θ, θ', k, k', o, o', q, q'⟩ := sMemEval A P tendstoGtCompletion coeffIffRange fb mk pMemIdeal h h' m c g t t' h₁.cp cbImpl z z'
  exact ⟨γ, g, d, ⟨Q, _, δ₂, _, h₂⟩, θ, θ', k, k', _, o, o', q, q', x.comp e.symm.toRingHom, y, _, (h₂.on _ _ _).2 ⟨by rwa [eeImpl], rfl⟩,
    fun r c0 => hx _ fun i => algebraMapIff_10 aevalEqPolynomial tendstoGtCompletion hp δ₂.grImpl h₂.cp (dualNumber_4 h₂) e.symm.toRingHom c₁.tendstoGtCompletion c0 _⟩
omit A P

theorem ofNatCond (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (tendstoGtCompletion : AddSubmonoidProjCondition) (residueEqZero_2 : EtaleValuationSubringCondition) (submoduleSystem_5 : SubringSubgroupEquivCondition) (pt : SubmoduleCondition_6) (coeffIffRange : IsOfFinAddOrderLinearIndependent) (mapDomainEqDegree : StdHomogeneousCondition) (fb : IdealMvPolynomialCondition_3) (minAnalyticAt : SubringCoprimeCondition) (mk : EtaleCoordinatesToRingHomCondition)
    (pMemIdeal : EtaleCoordinatesOverCondition) (sat : IsAlgClosedIntermediateField) : logHeightDistinct := fun D C s K W _ H N A p _ v P 𝒢 ok => ⟨by
  rintro a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ i f f' cf cf' B _ ξ finiteIndexInProof cbImpl dbImpl e
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, eSImpl, c, z, z'⟩ := lamIdentity_141 A P fb sat h h' cf cf' cbImpl dbImpl (ξ := ξ) (finiteIndexInProof := finiteIndexInProof) fun l l' => by rw [e, e, mul_comm]
  have c : subringMvPolynomial_3 δ₁ δ' η' := ⟨le_sup_right.trans eSImpl.ge, c⟩
  obtain ⟨x, y, t⟩ := δ₁.pt
  obtain ⟨y', t'⟩ := ((mapDomainEqDegree _ _ _ _ W _ H N A p v P _ R' δ').2.1 (x.comp η')).1 rfl
  obtain ⟨-, p2, p3Impl⟩ := pt _ _ _ _ W _ H N A δ'.j
  exact cardBound_65 A P tendstoGtCompletion coeffIffRange fb mk pMemIdeal h h' m c t (((p3Impl _ _ _ _ δ'.mulMemToSubmodule).2 y' y t').2 (((p2 _).2 y' y (t'.finrankBound δ'.mulMemToSubmodule.le)).1 (totalDegreeIffEval c t))) cbImpl z z',
  idealEqP A P aevalEqPolynomial tendstoGtCompletion submoduleSystem_5 pt coeffIffRange mapDomainEqDegree fb mk pMemIdeal sat, by
  rintro M a ⟨R, _, δ, ι, h⟩ i f cf k _ _ _ ξ ⟨T, hT, ho⟩
  let β := algebraMap (PowerSeries k) (LaurentSeries k)
  let χ := (ξ.comp ι).comp δ.φ
  have p0 : (p : PowerSeries k) = 0 := by rw [← map_natCast PowerSeries.C, CharP.cast_eq_zero, map_zero]
  have p1 : (p : LaurentSeries k) = 0 := by rw [← map_natCast β, p0, map_zero]
  have q : ∀ l, χ (pairIdentity A _ l) = χ (pairIdentity A _ i) * ξ (f l) := fun l => (congrArg ξ (co A P sat h cf l)).trans (map_mul _ _ _)
  have o := mul_ne_zero_iff.1 (((q _).symm.trans ((congrArg χ (pairEqBase A)).trans (map_one χ))).trans_ne one_ne_zero)
  obtain ⟨l₀, n₀, m₀⟩ := Set.exists_min_image {l | ξ (f l) ≠ 0} (fun l => (ξ (f l)).order) (Set.toFinite _) ⟨_, o.2⟩
  have hAlgebraicIndependentEqOfComp : Function.Injective β := IsFractionRing.injective _ _
  obtain ⟨Y, χ', y1Impl, y2, hRLeY⟩ := mvPolynomialIffValuation χ β hAlgebraicIndependentEqOfComp
  have natDegreeBound : ∀ l' l, ξ (f l') ≠ 0 → (ξ (f l) ≠ 0 → (ξ (f l')).order ≤ (ξ (f l)).order) → W.f l' l ∈ Y := fun l' l n u =>
    Set.mem_of_eq_of_mem (div_div_div_cancel_right₀ (A.valueNeZero_12 _) _ _).symm (y2 (pairIdentity A _ l) (pairIdentity A _ l') ((q l').trans_ne (mul_ne_zero o.1 n)) (by
      rw [q l, q l', mul_div_mul_left _ _ o.1]; exact isDiscreteValuationRingNeTop n u))
  have instMaxInProof_2 : ∀ l, ξ (f l) ≠ 0 → W.ζ 1 l ≠ 0 := fun l n z => mul_ne_zero o.1 n (by
    rw [← q, show pairIdentity A _ l = 0 from Subtype.ext (div_eq_zero_iff.2 (.inl z)), map_zero])
  obtain ⟨j', le⟩ := cenImpl A χ' y1Impl (fun c => div_one (W.κ c) ▸ y2 (mvPolynomialInProof A _ c) 1 (by simp) (by
      rw [map_one, div_one]
      exact (IsIntegrallyClosed.isIntegral_iff (R := PowerSeries k)).1 (isIntegralInProof_50 (χ.comp (mvPolynomialInProof A _)) (RingOfIntegers.isIntegral c))))
    (fun l => natDegreeBound l₀ l n₀ (m₀ l)) (instMaxInProof_2 _ n₀) (map_natCast (PowerSeries.C (R := k)) N ▸ (Ne.isUnit fun z =>
      P.pr.2.1 (((CharP.cast_eq_zero_iff k p N).1 z).mul_left 3)).map _) hT fun l m => (IsUnit.of_mul_eq_one
        ⟨_, natDegreeBound l l₀ (ho l m).1 ((ho l m).2 l₀)⟩ (Subtype.ext ((isForm (instMaxInProof_2 _ (ho l m).1) _).trans (div_self (instMaxInProof_2 _ n₀))))).map χ'
  obtain ⟨_, ValuationSubringOverCondition, _, δs, -, hδ⟩ := (minAnalyticAt _ _ _ _ W _ H N A p v P).2.2 𝒢 ok M δ.mulMemToSubmodule.idealMembership_2.1 δ.isRelPrimeBind
  obtain ⟨a', rfl, x, hx⟩ := hδ j' k (PowerSeries.constantCoeff.comp (χ'.comp (inclusion le))) fun b c e u => by
    obtain ⟨w, hw⟩ := isKillingDistinct A Fact.out δ u
    have := hRLeY (inclusion le b) 1 1 (mvPolynomialInProof A _ c) ((one_mul _).trans (e.trans (mul_one _).symm))
    rw [map_one, one_mul, show χ (mvPolynomialInProof A _ c) = _ from congrArg (ξ.comp ι) hw, map_mul, map_natCast, p1, zero_mul, zero_mul] at this
    exact (congrArg PowerSeries.constantCoeff ((map_eq_zero_iff β hAlgebraicIndependentEqOfComp).1 this)).trans (map_zero _)
  obtain ⟨x', e⟩ := (residueEqZero_2 _ _ _ (etaleLam A mvPolynomialEval_4 (δs a'))).2 k _ x (RingHom.ext fun b => (hx b).symm)
  replace e : ∀ b, x' ((δs a').φ b) = χ' (inclusion le b) := DFunLike.congr_fun e
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, eSImpl, c, z, z'⟩ := (fb _ _ _ _ W _ H N A p v P M R δ M _ (δs a')).1 _ ⊥ (ξ.comp ι) (β.comp x') Ideal.isPrime_bot p1
    (fun a u => by simp [Ideal.mem_bot.1 u]) (commuteInProof_11 p1).toIsHausdorff fun l l' u w u' w' e1 e2 e3Impl e4 => by
      rw [β.comp_apply, β.comp_apply, e, e]
      exact hRLeY _ _ u w (show u.1 * w'.1 = w.1 * u'.1 by rw [e1, e2, e3Impl, e4]; unfold DetIdentityAlgAlgebraicNumbersToData.f; ring)
  obtain ⟨x₁, y, t⟩ := δ₁.pt
  obtain ⟨-, δ', ⟨argInProof, -, smImpl⟩, t'⟩ := ((mapDomainEqDegree _ _ _ _ W _ H N A p v P _ _ (δs a')).2.1 (x₁.comp η')).2 y (totalDegreeIffEval ⟨le_sup_right.trans eSImpl.ge, c⟩ t)
  obtain ⟨R', _, ι', cp⟩ := (tendstoGtCompletion p _ _ _ Fact.out δ'.grImpl).1
  obtain ⟨b, e', h'⟩ := mk _ _ _ _ W _ H N A p v P _ _ δ' R' ι' cp
  obtain ⟨ω, rfl, -⟩ := up tendstoGtCompletion h' x' (commuteInProof_11 p0)
  obtain ⟨d, hd, θ, θ', g, g', ζ', u⟩ := cardBound_65 A P tendstoGtCompletion coeffIffRange fb mk pMemIdeal h h' m ⟨by rw [argInProof, eSImpl]; exact le_sup_right,
    fun a b n => (congrArg η' (smImpl a)).trans (c _ b n)⟩ t t' (commuteInProof_11 p1) z (finiteIndexInProof := β.comp ω) z'
  exact ⟨b, ⟨_, _, δ', _, h'⟩, d, hd, θ, θ', g, g', ζ', ω, u⟩⟩

end PureShimura.IntegralAffineCharts.ToIsHausdorffIsRegularTheory
