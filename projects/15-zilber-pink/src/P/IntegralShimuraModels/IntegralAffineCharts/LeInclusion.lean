import P.IntegralShimuraModels.IntegralAffineCharts.IsAlgebraicAlgHomIffLam

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.submoduleZMod_5
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData
open Subring (inclusion closure)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {y y' : MatrixMvPolynomialCondition D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : FlipCondition D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : valuationSubringInProof p} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l}
variable {R R' Q : Type} [CommRing R] [CommRing R'] [CommRing Q]
theorem den {k : Type} [Field k] [NumberField k] (f : k →+* ℂ) (g : 𝓞 k →+* V) (e : ∀ a, (g a).1 = f a) (hp : p ≠ 0)
    (lt : V.valuation p < 1) (w : k) (m : f w ∈ V) : ∃ s b : 𝓞 k, IsUnit (g s) ∧ (s : k) * w = b := by
  let 𝔭 := (IsLocalRing.maximalIdeal V).comap g
  have n : 𝔭 ≠ ⊥ := fun z => Nat.cast_ne_zero.2 hp (z.le (show (p : 𝓞 k) ∈ 𝔭 from by
    rw [Ideal.mem_comap, map_natCast]; exact (V.valuation_lt_one_iff p).2 lt))
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 k) n (Localization.AtPrime 𝔭)
  obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 k) w
  have c0 : algebraMap _ k c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  obtain ⟨r, h⟩ := ValuationRing.cond (algebraMap _ (Localization.AtPrime 𝔭) a) (algebraMap _ _ c)
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl r
  have u : IsUnit (g s) := IsLocalRing.notMem_maximalIdeal.1 s.2
  simp only [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul,
    (IsLocalization.injective _ 𝔭.primeCompl_le_nonZeroDivisors).eq_iff] at h
  rcases h with h | h <;> have h := congrArg (algebraMap _ k) h <;> rw [map_mul, map_mul] at h
  · have q : algebraMap _ k b * (algebraMap _ k a / algebraMap _ k c) = algebraMap _ k s.1 := by field_simp; linear_combination h
    exact ⟨b, s, isUnit_of_mul_isUnit_left (y := ⟨_, m⟩) (by
      rwa [show g b * ⟨_, m⟩ = g s from Subtype.ext ((congrArg (· * _) (e b)).trans
        ((f.map_mul _ _).symm.trans ((congrArg f q).trans (e s).symm)))]), q⟩
  · exact ⟨s, b, u, show algebraMap _ k s.1 * _ = algebraMap _ k b by field_simp; linear_combination -h⟩
theorem isDomainIdeal [IsDomain R] : IsDomain (R ⧸ Ideal.span {((0 : ℕ) : R)}) :=
  (Ideal.Quotient.isDomain_iff_prime _).2 (by rw [Nat.cast_zero, Ideal.span_singleton_zero]; exact Ideal.isPrime_bot)
variable (A : W.FinFiniteDimensionalAlgebraicData H N)
def codRestrictDual (j) : 𝓞 K →+* W.S j := W.κ.codRestrict _ A.setoidBoundLeRflMem
def dualInProof_2 (j : Fin W.n) (l : Fin (C.r 3)) : W.S j := ⟨W.f (W.i j) l, A.setoidBoundLeRflMem_2 l⟩
def evalIdentity_7 (j j' : Fin W.n) : W.S j := ⟨_, A.evalBoundValuationSubringMem j'⟩
def kV (V : ValuationSubring ℂ) : 𝓞 K →+* V := ((algebraMap K ℂ).comp (algebraMap _ K)).codRestrict V fun a => by
  obtain ⟨c, x, -, z⟩ := A.zilberPinkHeightsIdentity a
  obtain ⟨c', m, e⟩ := topIffAlgebraicNumbers.1 (A.toSubringMembership_4 V a)
  rw [(algebraMap AlgebraicNumbersImpl W.F).injective (e.trans z), x] at m
  exact m
theorem evalIdentityEqEval_3 (μ : W.S j →+* R) : μ (evalIdentity_7 A j j') = eval₂ (μ.comp (codRestrictDual A j)) (μ ∘ dualInProof_2 A j) (W.U j') := by
  rw [← eval₂_comp_left]
  exact congrArg μ (Subtype.ext (eval₂_comp_left (W.S j).subtype (codRestrictDual A j) (dualInProof_2 A j) (W.U j')).symm)
theorem evalIdentityEqOne : evalIdentity_7 A j j * ⟨_, (A.setoidBound.1 le_rfl).2.2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ (A.gen j).2.1)
theorem leftInvEqRightInvMapMulEq {μ ν : W.S j →+* R} (k : μ.comp (codRestrictDual A j) = ν.comp (codRestrictDual A j)) (f : μ ∘ dualInProof_2 A j = ν ∘ dualInProof_2 A j) : μ = ν := by
  have i : ∀ a b, b * a = 1 → μ b = ν b → μ a = ν a := fun a b e h => left_inv_eq_right_inv (a := μ b)
    (by rw [← map_mul, mul_comm, e, map_one]) (by rw [h, ← map_mul, e, map_one])
  refine ringHomClosureLeEq (A.gen j).1 ?_
  rintro ⟨_, m⟩ ((⟨a, rfl⟩ | ⟨l, rfl⟩) | rfl | rfl)
  exacts [DFunLike.congr_fun k a, congrFun f l, i _ N (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne'))) (by simp),
    i _ _ (evalIdentityEqOne A) (by rw [evalIdentityEqEval_3, evalIdentityEqEval_3, k, f])]
include A
theorem detDistinctSubringIdentity (m : b ∈ S) (n : b ≠ 0) (e : T = subringInProof_25 S b m) (le : S ≤ T) {ε : T →+* ℂ} (h : W.Pt y (ε.comp (inclusion le))) : W.Pt y ε := by
  subst e
  rintro ⟨a, k, f⟩
  have u : ε ⟨b, le m⟩ ^ k ≠ 0 := pow_ne_zero _ ((IsUnit.of_mul_eq_one ⟨_, subringMembership_10 m⟩ (Subtype.ext (mul_inv_cancel₀ n))).map ε).ne_zero
  have := A.evalLePow (h ⟨_, f⟩) ((h ⟨b, m⟩).pow k) u
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ n), show (ε.comp (inclusion le)) ⟨_, f⟩ = ε ⟨b, le m⟩ ^ k * ε ⟨a, k, f⟩ by
    rw [← map_pow, ← map_mul]; rfl, show (ε.comp (inclusion le)) ⟨b, m⟩ = ε ⟨b, le m⟩ from rfl, mul_div_cancel_left₀ _ u] at this
theorem injectiveLam (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (δ : W.CardSubMembershipCondition v M R) : Function.Injective δ.lam := (injective_iff_map_eq_zero _).2 fun a h => by
  have e := (etaleIff A mvPolynomialEval_4 _).2 δ.mulMemToSubmodule.etaleLam
  have q := (mvPolynomialEval_4 _ _ _ e).2.2.2.1 R δ.lam
  have := δ.grImpl.2.1
  simpa using q.2 0 (q.1.1 δ.grImpl.1) ⟨e, inferInstance, isDomainIdeal⟩ ⟨δ.grImpl.1, this, isDomainIdeal⟩ a (h ▸ dvd_zero _)
variable (P : W.PrimeSubgroupEquivEtaleLamToData N v)
include P
theorem isUnitInProof_107 (δ : W.CardSubMembershipCondition v M R) (ξ : R →+* Q) {I : Ideal Q} (h : (p : Q) ∈ I) (h' : ∀ a ∈ I, IsUnit (1 + a)) (a : 𝓞 K)
    (u : IsUnit (kV A v.V a)) : IsUnit ((ξ.comp δ.φ).comp (codRestrictDual A _) a) := by
  have := A.fin.1
  have : NumberField K := {}
  have := (Ideal.Quotient.isDomain_iff_prime _).1 δ.grImpl.2.2
  obtain ⟨x, y, e⟩ := δ.pt
  obtain ⟨c, i, m, f⟩ := ((Ideal.comap_isPrime (δ.φ.comp (codRestrictDual A _)) (Ideal.span {(p : R)})).isMaximal fun z =>
    Nat.cast_ne_zero.2 P.pr.1.ne_zero (z.le (show (p : 𝓞 K) ∈ _ from by
      rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _))).exists_inv (x := a) fun m => by
    have := map_dvd x (Ideal.mem_span_singleton.1 m)
    rw [map_natCast, show x (δ.φ.comp (codRestrictDual A _) a) = kV A v.V a from Subtype.ext ((e _).toPIdentity (A.lamBound_11 e.zModIff a))] at this
    exact v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_dvd_unit this u))
  have := h' _ (neg_mem (I.mem_of_dvd (map_dvd ξ (Ideal.mem_span_singleton.1 m)) ((map_natCast ξ p).symm ▸ h)))
  rw [show 1 + -ξ (δ.φ.comp (codRestrictDual A _) i) = (ξ.comp δ.φ).comp (codRestrictDual A _) (c * a) by rw [eq_sub_of_add_eq f, map_sub, map_one, sub_eq_add_neg]; rfl,
    map_mul] at this
  exact isUnit_of_mul_isUnit_right this
theorem ringHomSubEqZeroEq (h : IsHausdorff (Ideal.span {(p : Q)}) Q) {μ ν : 𝓞 K →+* Q} (e : ∀ a, IsUnit (kV A v.V a) → IsUnit (μ a))
    (e' : ∀ a, IsUnit (kV A v.V a) → IsUnit (ν a)) : μ = ν := RingHom.ext fun a => sub_eq_zero.1 (isHausdorff h fun k => by
  have := A.fin.1
  have : NumberField K := {}
  obtain ⟨z, m⟩ := approx P k _ (a : K).2 (kV A v.V a).2
  obtain ⟨c, b, u, f⟩ := den (algebraMap K ℂ) (kV A v.V) (fun _ => rfl) P.pr.1.ne_zero v.lt ((a - z) / p ^ k) (by simpa using m)
  have p0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
  have g : (p : 𝓞 K) ^ k ∣ c * (a - z) := ⟨b, RingOfIntegers.ext (by
    simp only [map_mul, map_sub, map_pow, map_natCast, map_intCast]
    rw [← show algebraMap _ K c * _ = algebraMap _ K b from f]; field_simp)⟩
  have q : ∀ μ : 𝓞 K →+* Q, IsUnit (μ c) → (p : Q) ^ k ∣ μ a - z := fun μ u => u.dvd_mul_left.1 (by simpa using map_dvd μ g)
  simpa using dvd_sub (q μ (e c u)) (q ν (e' c u)))
omit A P in
theorem ringHomBound (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) (glue : LocMeasureCondition_3) (push : DimEvalCondition) (isRegularPos : SubmoduleConditionIdealCondition) (matrixEqExp : PtsCardCarrierCondition) (pt : SubmoduleCondition_6) (reg : IsOfFinAddOrderLinearIndependent) : IdealMvPolynomialCondition_3 := by
  refine fun D C s K W l H N A p _ v P M R _ δ M' R' _ δ' => ⟨fun B _ I ξ finiteIndexInProof i1Impl i2Impl i3Impl i4Impl h => ?_, fun d α η' x y k e h f a a' => ?_⟩
  · have e := A.subringIdentity_12 δ.mulMemToSubmodule.le δ'.j
    have n := A.detDistinct_2 (j' := δ'.j) botLtIdentity (A.valueNeZero_12 δ.j)
    have r := subringInProof_327 A P δ.mulMemToSubmodule δ'.j
    have kkImpl := ringHomSubEqZeroEq A P i4Impl (isUnitInProof_107 A P δ ξ i2Impl i3Impl) (isUnitInProof_107 A P δ' finiteIndexInProof i2Impl i3Impl)
    have c : ∀ l, finiteIndexInProof (δ'.φ (dualInProof_2 A _ (W.i δ.j))) * ξ (δ.φ (dualInProof_2 A _ l)) = finiteIndexInProof (δ'.φ (dualInProof_2 A _ l)) := fun l => by
      rw [mul_comm, h l _ _ 1 (dualInProof_2 A _ l) _ rfl (div_self (A.valueNeZero_12 δ.j)).symm rfl rfl, map_one, map_one, one_mul]
    obtain ⟨ε, hε⟩ := inclusionIdentity _ n e le_sup_left (ξ.comp δ.lam) (by
      obtain ⟨m, q⟩ := A.submoduleMemSubring δ'.j
      have := (IsUnit.of_mul_eq_one _ (evalIdentityEqOne A)).map (finiteIndexInProof.comp δ'.φ)
      rw [evalIdentityEqEval_3, ← kkImpl, show finiteIndexInProof.comp δ'.φ ∘ dualInProof_2 A _ = _ from funext fun l => (c l).symm, q] at this
      exact (evalIdentityEqEval_3 A (ξ.comp δ.φ)).symm ▸ isUnit_of_mul_isUnit_right this : IsUnit (ξ.comp δ.φ (evalIdentity_7 A _ _)))
    have g : ∀ a, ε (inclusion r.le a) = ξ (δ.φ a) := fun a => DFunLike.congr_fun hε (inclusion δ.mulMemToSubmodule.le a)
    have w : ε.comp (inclusion le_sup_right) = finiteIndexInProof.comp δ'.φ := leftInvEqRightInvMapMulEq A (RingHom.ext fun a => (g (codRestrictDual A _ a)).trans (DFunLike.congr_fun kkImpl a)) (funext fun l => by
      have := c (W.i δ'.j)
      rw [show dualInProof_2 A δ'.j (W.i δ'.j) = 1 from Subtype.ext (div_self (A.valueNeZero_12 _)), map_one, map_one, ← g] at this
      refine ((one_mul _).symm.trans ?_).trans (c l)
      rw [← this, mul_assoc, ← g]
      exact congrArg _ ((ε.map_mul _ _).symm.trans (congrArg ε (Subtype.ext (isForm (A.valueNeZero_12 _) _)))))
    obtain ⟨Q₁, _, η₁, μ, ζ₁, g1, e1, rfl, rfl, -⟩ := push _ R _ δ.grImpl.1 p _ _ B δ.lam _ I ξ ε P.pr.1 (inclusionEtale _ n e le_sup_left) i1Impl i2Impl i3Impl hε.symm
    obtain ⟨Q, _, η₂, η', ζ, g2, e2, rfl, rfl, -⟩ := push _ Q₁ _ g1.1 p _ _ B (μ.comp (inclusion le_sup_right)) δ'.φ I ζ₁ finiteIndexInProof P.pr.1
      ((etaleIff A mvPolynomialEval_4 _).1 δ'.grImpl.1) i1Impl i2Impl i3Impl w
    have e3Impl : ∀ a, η₂ (η₁ (δ.lam a)) = η₂ (μ (inclusion le_sup_left a)) := fun a => congrArg η₂ (DFunLike.congr_fun e1 a)
    have e4 : (η₂.comp η₁).comp δ.φ = (η₂.comp μ).comp (inclusion r.le) := RingHom.ext fun a => e3Impl _
    obtain ⟨x, y, t, -⟩ := up δ A P isRegularPos pt (η₂.comp η₁) g2 1 (oneDivisibility g2)
    have cc := fun a b => (reg D C s K W l H N A δ.j δ.j).2.1 1 (one_mem _) a b
    rw [Units.val_one, matrixEqOne_5, sup_idem] at cc
    exact ⟨Q, _, ⟨δ.j, _, r, δ.isRelPrimeBind, η₂.comp μ, _, e4 ▸ g2, e4 ▸ existsSubsemiringDepUnits δ.iso _, x, y, detDistinctSubringIdentity A _ n e le_sup_left fun a =>
      (congrArg (comapIffValuation_3 v x) (e3Impl a)) ▸ t a⟩, η₂.comp η₁, η', ζ, ⟨⟨1, botLtIdentity⟩, fun a => ⟨(A.aIdentity_42 a.1).symm ▸ le_sup_left (a := δ.S) a.2,
        (e3Impl a).trans (congrArg (η₂.comp μ) (Subtype.ext (A.aIdentity_42 a.1).symm))⟩, fun a b => (cc a b).imp (r.le ·) (r.le ·)⟩, rfl, rfl,
      fun a b f => (DFunLike.congr_fun e2 a).symm.trans (congrArg (η₂.comp μ) (Subtype.ext f)), rfl, rfl⟩
  · have r := subringInProof_277 A P mvPolynomialEval_4 aevalEqPolynomial glue matrixEqExp k h δ.mulMemToSubmodule e δ'.mulMemToSubmodule
    obtain ⟨le, n1, n2Impl, toNNRealSubmodule⟩ := existsIsNoetherianRingIsIntegrally (α := α) A mvPolynomialEval_4 δ'.mulMemToSubmodule
    let μ := (η'.comp δ'.lam).comp (auxData δ'.S (W.π α : W.F →+* W.F)).symm.toRingHom
    have a2 : W.Pt y ((comapIffValuation_3 v x).comp μ) := fun b => by rw [← aIdentity_63 b]; exact (A.pull d α k y a.zModIff _ _).2 (a' _)
    have t := polynomialEqEval a.zModIff (sup_le a.le a2.le)
    have := δ.grImpl.2.1
    obtain ⟨ν, e1, e2⟩ := (glue _ _ _ _ h.1 le n1 n2Impl (inclusionEtale_2 A mvPolynomialEval_4 aevalEqPolynomial k h δ.mulMemToSubmodule) toNNRealSubmodule).2 R ℂ δ.lam μ (comapIffValuation_3 v x) _ (injectiveLam A mvPolynomialEval_4 δ)
      (RingHom.ext (by
        rintro ⟨_, b, m, rfl⟩
        exact (f ⟨b, m⟩ _ rfl).symm.trans (congrArg (η'.comp δ'.lam) ((auxData δ'.S _).symm_apply_apply ⟨b, δ'.mulMemToSubmodule.le m⟩).symm)))
      (a.toPIdentity (t.finrankBound _)) (a2.toPIdentity (t.finrankBound _))
    have e3Impl : δ.φ = ν.comp (inclusion r.le) := RingHom.ext fun a => (DFunLike.congr_fun e1 _).symm
    have t' : W.Pt y ((comapIffValuation_3 v x).comp ν) := Pt.submoduleEqTop (by rw [RingHom.comp_assoc, e1]; exact a) (by rw [RingHom.comp_assoc, e2]; exact a2)
    have le' : δ.S ≤ δ.S ⊔ W.pS α δ'.S := le_sup_left
    exact ⟨⟨δ.j, _, r, δ.isRelPrimeBind, ν, δ.g, e3Impl ▸ δ.grImpl, e3Impl ▸ δ.iso, x, y, t'⟩, ⟨⟨d, k⟩, fun b => ⟨le_sup_right (a := δ.S) ⟨b, b.2, rfl⟩,
      (congrArg (η'.comp δ'.lam) ((auxData δ'.S _).symm_apply_apply b).symm).trans (DFunLike.congr_fun e2 (auxData δ'.S _ b)).symm⟩,
      fun a b => (h.2 a b).imp (le' ·) (le' ·)⟩, t', fun _ _ _ _ _ _ m => ⟨m.1, fun a => let ⟨b, c⟩ := m.2.1 a
        ⟨le' b, c.trans (DFunLike.congr_fun e1 _).symm⟩, fun a b => (m.2.2 a b).imp (le' ·) (le' ·)⟩⟩
end PureShimura.IntegralAffineCharts.submoduleZMod_5
