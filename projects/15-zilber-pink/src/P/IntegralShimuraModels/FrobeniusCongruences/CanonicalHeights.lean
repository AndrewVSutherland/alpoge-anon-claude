import P.IntegralShimuraModels.FrobeniusCongruences.MulStrictBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.P
open MvPowerSeries PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.distLeAdd.T
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : toLexInProof m} {τ : matrixInProof_7 T}
variable {w : ValuationSubring T.Ω} {y : T.X}

theorem valuationLtOne_142 {L : Type} [Field L] (O : ValuationSubring L) (hp : p.Prime) (lt : O.valuation p < 1) {a b : L} (ha : a ∈ O) (hb : b ∈ O)
    {e : ℕ} (h : O.valuation (a ^ p ^ e - b ^ p ^ e) < 1) : O.valuation (a - b) < 1 := by
  have k : ∀ a : O, IsLocalRing.residue O a = 0 ↔ O.valuation (a : L) < 1 := fun a =>
    (IsLocalRing.residue_eq_zero_iff _).trans (O.valuation_lt_one_iff _)
  haveI : CharP (IsLocalRing.ResidueField O) p :=
    (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast (IsLocalRing.residue O), k]; simpa using lt)
  haveI := Fact.mk hp
  have := (k ((⟨a, ha⟩ : O) ^ p ^ e - (⟨b, hb⟩ : O) ^ p ^ e)).2 h
  rw [map_sub, map_pow, map_pow, ← sub_pow_char_pow, ← map_sub] at this
  exact (k ((⟨a, ha⟩ : O) - ⟨b, hb⟩)).1 (pow_eq_zero_iff (pow_ne_zero e hp.ne_zero) |>.1 this)
theorem singleEqInr (W : submoduleInProof_3 m V τ w) {f : T.R} (h : subringInProof_21 V (τ f)) (u : V.valuation (constantCoeff (τ f)) = 1) : w.valuation (T.ι f) = 1 :=
  (valuationIffCoeff w (W.2 f h).1).2 fun l => u.not_lt ((W.2 f h).2.1 l 0)
theorem withTopLtAdd (W : submoduleInProof_3 m V τ w) {f : T.R} (h : subringInProof_5 V (τ f)) : w.valuation (T.ι f) < 1 := (W.2 f (subringInProof_111 h)).2.2 h
theorem scaleRootsIffEval {L : Type} [Field L] (O : ValuationSubring L) (a : T.R →+ L) (h : ∀ j, ∀ f ∈ m.B V A, T.matrixInProof_16 j f → O.valuation (a f) < 1) :
    ∀ f ∈ m.B V A, O.valuation (a f) < 1 := fun f r => by
  rw [fEqRange f, map_sum]; exact O.valuation.map_sum_lt one_ne_zero fun j _ => h j _ (gamMembership r j) (matrixGam f j)
theorem selSubDep (cn : ClosureIsPreconnectedCondition) (inj : ValuationSubringAevalCondition) : TopCanonicalHeightsCondition := by
  intro T m V p G e s g Φ x I τ σ Ψ A B F S l etaleLam cp γ hγ
  obtain ⟨constantCoeffEqAdd, cg⟩ := mulStrictBound_2 inj T m V p G e s g Φ x I τ σ Ψ A B F S l etaleLam
  obtain ⟨c, -⟩ := B.isMaximalIffAlgebraMap
  obtain ⟨w, W⟩ := matrixMemSubgroup inj T m V p G x I τ c
  obtain ⟨hp, K, π, s', differentiableOnGtEval, valuationLtOne⟩ := id G
  obtain ⟨A', le, l'⟩ := m.subringInProof_39 ((T.up A l.1).2.1 _ (mulAssocSubgroupMem l.1 g))
  obtain ⟨ι, _, a, a1, ⟨i₀, a2⟩, a3⟩ := affineHeightLeAdd (m := m) l.2.1 l'.op
  have cm : ∀ d f, (w.comap (T.ext (T.ρ d).toRingEquiv).toRingHom).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (T.ρ d f)) < 1 := fun d f =>
    (comapIffValuation_8 _ _ _).trans (by rw [show (T.ext (T.ρ d).toRingEquiv).toRingHom (T.ι f) = T.ι (T.ρ d f) from isFractionRingRingEquivOfRingEquivEq _ _])
  obtain ⟨Q, _, hQ⟩ := W.1.cenImpl A'
  choose R R1Impl R2Impl using fun i => (W.1.comapSubmodule (mul_mem hγ (l.2.1 (a1 i)))).cenImpl A'
  obtain ⟨i, -, hi⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := R) i₀ i₀ (fun i _ _ _ => R1Impl i) (I := Q)).1 fun b hb => by
    have n := (hQ (∏ i, ⟨_, l'.adjoinLeSubmodule V (l.2.1 (a1 i)) b.2⟩)).1 (Q.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
      ((congrArg (· ∈ Q) (Subtype.ext ((m.valuationBound_12.1 b.2).1 _ a2) : ⟨_, l'.adjoinLeSubmodule V (l.2.1 (a1 i₀)) b.2⟩ = b)).mpr hb))
    rw [SubmonoidClass.coe_finset_prod] at n
    have := (cm _ _).1 (cn T m V K π s' p hp differentiableOnGtEval valuationLtOne cp A l.1 l.2.1 etaleLam w _ W.1 (W.1.comapSubmodule hγ) _ (m.valuationBound_12.2 ⟨(a3 _ (m.valuationBound_12.1 b.2).1).2.2,
      (m.valuationBound_12.1 (prod_mem fun i _ => l'.adjoinLeSubmodule V (l.2.1 (a1 i)) b.2)).2⟩) n)
    by_contra z
    refine this.ne ?_
    rw [map_prod, map_prod, map_prod]
    exact Finset.prod_eq_one fun i t => (valuationIffCoeff w (W.1.int (m.valuationBound_12.1 (l'.adjoinLeSubmodule V hγ (l'.adjoinLeSubmodule V (l.2.1 (a1 i)) b.2))).2)).2 fun v =>
      z (Set.mem_biUnion t ((R2Impl i b).2 ((cm _ _).2 (mulIdentity_26 γ (a i) b.1 ▸ v))))
  have d0 := mul_mem hγ (l.2.1 (a1 i))
  have st : ∀ n : ℕ, ∀ b ∈ m.B V A', w.valuation (T.ι b) < 1 → w.valuation (T.ι (T.ρ ((γ * a i) ^ n) b)) < 1 := fun n b r v => by
    induction n with
    | zero => simpa using v
    | succ n k => rw [pow_succ', mulIdentity_26]; exact (cm _ _).1 ((R2Impl i _).1 (hi ((hQ ⟨_, l'.adjoinLeSubmodule V (pow_mem d0 n) r⟩).2 k)))
  have d1 := Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd (m.op.2 _ (mulAssocSubgroupMem m.op.1 g)) d0 (n := (ixImpl m m g).factorial)
    fun _ => Nat.dvd_factorial
  have d2 : ((γ * a i) ^ (ixImpl m m g).factorial)⁻¹ * γ ^ (ixImpl m m g).factorial ∈ A := by
    haveI := l.2.2
    refine (QuotientGroup.eq (s := A.subgroupOf m.Γ) (a := (⟨_, d0⟩ : m.Γ) ^ (ixImpl m m g).factorial) (b := (⟨γ, hγ⟩ : m.Γ) ^ (ixImpl m m g).factorial)).1 ?_
    rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.eq.2 (show (⟨_, d0⟩ : m.Γ)⁻¹ * ⟨γ, hγ⟩ ∈ A.subgroupOf m.Γ by
      simpa [Subgroup.mem_subgroupOf] using a1 i)]
  have sf : ∀ f ∈ T.aevalEqU A', w.valuation (T.ι f) < 1 → w.valuation (T.ι (T.ρ ((γ * a i) ^ (ixImpl m m g).factorial) f)) < 1 := fun f r v => by
    obtain ⟨t, t1, u, u1, t2, t3Impl⟩ := valuationLtOne.detLog l'.le W.1 r (subgroupRingAut _).one_mem one_ne_zero (by simpa using (w.valuation_le_one_iff _).1 v.le)
    obtain ⟨M, M0, -, hM⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (m.op.2 _ l'.op) d1.2
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero M0.ne'
    rw [mul_one] at t3Impl
    have := st (ixImpl m m g).factorial u u1 (by rwa [← t3Impl, map_mul, map_mul, t2, one_mul])
    rwa [← t3Impl, map_mul, map_mul, map_mul, (valuationIffCoeff w (W.1.int (m.valuationBound_12.1 (l'.adjoinLeSubmodule V d1.2 t1)).2)).2 fun z => t2.not_lt (by
      have := st ((ixImpl m m g).factorial * M) _ (l'.adjoinLeSubmodule V d1.2 t1) z
      rwa [← mulIdentity_26, pow_mul, ← pow_succ, (m.valuationBound_12.1 t1).1 _ hM.1] at this), one_mul] at this
  refine ⟨_, ⟨d1.2, d1.1⟩, d2, ?_⟩
  generalize (γ * a i) ^ (ixImpl m m g).factorial = d at d1 sf
  obtain ⟨γ', r, k⟩ := (subringSubtype T m A l.1).1 T.R ((T.ρ (g * d * g⁻¹) : T.R →+* T.R).comp Ψ.toRingHom) Ψ.toRingHom _ le_rfl fun f t =>
    m.fMembership_3 (V := ⊤) (K := ⊤) (m.powBoundInProof_5 (S := (m.A ⊤ ⊤).comap Ψ.toRingHom) (fun c _ => let ⟨_, _, e⟩ := algebraMapIdentity_126 S.1.1 c
      e.symm.subst (motive := (· ∈ m.A ⊤ ⊤)) (m.supportedMembership trivial)) (fun j => (S.2.1 j).symm.subst (motive := (· ∈ m.A ⊤ ⊤)) (m.lamMembership ⊤ j))
      (m.lieEqTop t)) _ d1.1
  replace k : ∀ f ∈ T.aevalEqU A, T.ρ (g * d * g⁻¹) (Ψ f) = Ψ (T.ρ γ' f) := k
  have toSubmoduleInProof_3 : ∀ {d}, d ∈ m.Γ → ∀ f ∈ m.B V A, T.ι (T.ρ d f) ∈ w := fun r f t => W.1.int (m.valuationBound_12.1 ((mvPolynomialInProof_3 l).adjoinLeSubmodule V r t)).2
  let φ (d : T.G) (r : d ∈ m.Γ) := (T.ι.comp ((T.ρ d : T.R →+* T.R).comp (m.B V A).subtype)).codRestrict w fun f => toSubmoduleInProof_3 r f.1 f.2
  have := (injSubringIdentity inj T m V p G A l.1 l.2.1 etaleLam).2 w _ (φ d d1.2) (φ γ' r) (IsLocalRing.maximalIdeal.isMaximal w).ne_top
    (fun f t => Subtype.ext (congrArg T.ι ((m.fMembership_3 t _ d1.2).trans (m.fMembership_3 t _ r).symm)))
    (c.1.2.imp fun n v => ⟨v.1, fun f t => (w.valuation_eq_one_iff _).2 (by
      change w.valuation (T.ι (T.ρ d f.1)) = 1
      rw [t, m.fMembership_3 (m.aevalMemDegree V (K := ⊤) n) _ d1.2]
      exact singleEqInr W (subringInProof_116 inj G c (m.aevalMemDegree V n)) (by rw [c.2.2.1, v.2]))⟩) fun f => (w.valuation_lt_one_iff _).2
    (scaleRootsIffEval w ((T.ι.comp (T.ρ d : T.R →+* T.R)).toAddMonoidHom - (T.ι.comp (T.ρ γ' : T.R →+* T.R)).toAddMonoidHom) (fun j f t h => by
      have f1 := (m.valuationBound_12.1 t).1
      have valuationSubringValuation := m.fMembership_2 (I 0)
      have u := w.valuation.map_sub_lt (withTopLtAdd W ((cg j _ ((mvPolynomialInProof_3 l).adjoinLeSubmodule V r t) (matrixInProof_130 h)).2 (I 0))) (sf _ (wMemSubmodule le ((subgroupRingAut _).sub_mem
        ((subgroupRingAut _).mul_mem ((subgroupRingAut _).pow_mem (wMemSubmodule (inf_le_left.trans l.2.1) valuationSubringValuation) _) (wMemSubmodule inf_le_right
          (subEqZeroMatrixMembershipEq B.pb.1 ((S.2.2.1 f).2 f1)))) ((subgroupRingAut _).mul_mem ((subgroupRingAut _).pow_mem (wMemSubmodule inf_le_right (subEqZeroMatrixMembershipEq B.pb.1 (wMemSubmodule l.2.1 valuationSubringValuation))) _)
          ((subgroupRingAut _).pow_mem (wMemSubmodule inf_le_left f1) _)))) (withTopLtAdd W ((cg j f t h).2 (I 0))))
      simp only [map_sub, map_mul, map_pow, (mulIdentity_114 B.pb.1 d _).trans (congrArg Φ (k f f1)), subEqZeroMatrixMembershipEq B.pb.1 valuationSubringValuation d d1.1, valuationSubringValuation _ d1.2] at u
      rw [sub_sub_sub_cancel_left, ← mul_sub, map_mul, map_pow, singleEqInr W (B.fr _).1 (by rw [c.2.2.1, subringConstantCoeffEq B, (valuationIdentity_32 G c).2]), one_pow,
        one_mul] at u
      exact valuationLtOne_142 w hp (by simpa using (W.1.valuationIff_11 p).2 (by simpa using valuationLtOne.existsMvPolynomialTotalDegree.1)) (toSubmoduleInProof_3 d1.2 f t) (toSubmoduleInProof_3 r f t) u) f.1 f.2)
  intro f t
  obtain ⟨n, v⟩ := valuationLtOne.powMembership_10 hp t
  have := injectiveInProof_4 (congrArg Subtype.val (RingHom.congr_fun this ⟨_, v⟩))
  rw [k f t, show T.ρ d f = T.ρ γ' f by simpa [hp.ne_zero] using this]
theorem valuationEqOne_23 (h : m.Pt V y) : ∃ i, V.valuation (T.ev y (m.z i)) = 1 := by
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.hDegreeEqE.1.ne (by simpa using m.hDegreeEqE.2 _ k))
  obtain ⟨a, e⟩ := (dvd_pow_self (onePointSubfield m V i) (Finsupp.mem_support_iff.1 r)).trans (Finset.dvd_prod_of_mem (fun i => onePointSubfield m V i ^ c i) r)
  have e' : m.optionEquivLeftEqZero c = m.z i * a.1 := by simpa [onePointSubfield, optionEquivLeftEqZero, Finsupp.prod] using congrArg Subtype.val e
  rw [e', map_mul, map_mul] at u
  exact ⟨i, eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (h.1 i)) ((V.valuation_le_one_iff _).2 (m.vMembership h.1 _ a.2)) u.ge⟩
theorem motiveMulMem (h : m.Pt V y) {t : ℂˣ} (u : V.valuation t.1 = 1) : m.Pt V (t • y) :=
  ⟨fun i => (m.z1Impl i t y).symm.subst (motive := (· ∈ V)) (mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u.le) 1) (h.1 i)),
    h.2.imp fun c k => ⟨k.1, (congrArg _ (m.matrixDegree c t y)).trans (by rw [map_mul, map_pow, u, one_pow, one_mul, k.2])⟩⟩
theorem canonicalHeights_5 (inj : ValuationSubringAevalCondition) : AddSubgroupMatrixCondition_4 := by
  rintro T m V p G e s g Φ x I τ σ Ψ A B F S l etaleLam w A' y y' W le on pt ⟨ε, e1, e2, e3Impl⟩ mv fr
  obtain ⟨constantCoeffEqAdd, cg⟩ := mulStrictBound_2 inj T m V p G e s g Φ x I τ σ Ψ A B F S l etaleLam
  have submoduleSubfield_3 := le.trans inf_le_left
  have onePoint_3 := fun i => m.topBound l.2.1 (m.lamMembership V i)
  obtain ⟨θ, t1⟩ := linearIndependentGtSubmodule (Φ : T.R →ₐ[AlgebraicNumbersImpl] T.R) ε
  replace t1 : ∀ j f, T.matrixInProof_16 j f → θ f = Φ f * ε ^ j := t1
  obtain ⟨i, u⟩ := valuationEqOne_23 on.1
  have key : ∀ j, ∀ f ∈ m.B V A, T.matrixInProof_16 j f → V.valuation (T.ev y (m.z i) ^ (p ^ e * j) * T.ev (s • g • y) (Ψ f) -
      T.ev (s • g • y) (m.z i) ^ j * T.ev y f ^ p ^ e) < 1 := fun j f t h => by
    have b : Φ (Ψ f) * ε ^ j ∈ m.B V A' := m.valuationBound_12.2 ⟨(subgroupRingAut _).mul_mem (wMemSubmodule (le.trans inf_le_right) (subEqZeroMatrixMembershipEq B.pb.1
      (m.valuationBound_12.1 ((constantCoeffEqAdd f).2 t)).1)) ((subgroupRingAut _).pow_mem (m.valuationBound_12.1 e1).1 j), t1 j _ (S.1.2.1 j f h) ▸ m.isIntegralElemInProof (θ : T.R →+* T.R)
      (fun a r => (m.valuationBound_12.1 (m.powBoundInProof_5 (S := (m.B V A').comap (θ : T.R →+* T.R)) (fun c v => (θ.commutes c).symm.subst
        (motive := (· ∈ m.B V A')) (m.topBound (submoduleSubfield_3.trans l.2.1) (m.supportedMembership v))) (fun k => ((t1 1 _ (m.z1Impl k)).trans (by ring)).symm.subst
        (motive := (· ∈ m.B V A')) (e3Impl k)) r)).2) (m.valuationBound_12.1 ((constantCoeffEqAdd f).2 t)).2⟩
    have := on.2 (ε ^ j * (m.z i ^ (p ^ e * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ p ^ e)) (by
      convert sub_mem (mul_mem (pow_mem (cardLePow_5 submoduleSubfield_3 (onePoint_3 i)) (p ^ e * j)) b) (mul_mem (pow_mem (e3Impl i) j) (pow_mem (cardLePow_5 submoduleSubfield_3 t) (p ^ e))) using 1
      ring) (by
      rw [map_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((w.valuation_le_one_iff _).2 (W.1.int (m.valuationBound_12.1 (pow_mem e1 j)).2)))
        (withTopLtAdd W ((cg j f t h).2 i)))
    rwa [map_mul, map_mul, map_pow, map_pow, e2, one_pow, one_mul, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, B.pb.1,
      B.pb.1] at this
  have u' : V.valuation (T.ev (s • g • y) (m.z i)) = 1 := by
    obtain ⟨k, v⟩ := valuationEqOne_23 pt
    have := key 1 _ (onePoint_3 k) (m.z1Impl k)
    rw [Valuation.map_sub_swap, S.2.1, pow_one] at this
    exact eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (pt.1 i)) ((V.valuation_le_one_iff _).2 (pow_mem (on.1.1 k) (p ^ e)))
      (by rw [← map_mul, valuationEqOne_75 this (by rw [map_mul, map_pow, u, v, one_pow, one_mul])])
  have n0 : T.ev (s • g • y) (m.z i) ≠ 0 := fun z => by simp [z] at u'
  have fderivEqAdd : V.valuation (T.ev y (m.z i) ^ p ^ e / T.ev (s • g • y) (m.z i)) = 1 := by rw [map_div₀, map_pow, u, u', one_pow, div_one]
  let t := Units.mk0 _ fun z => zero_ne_one ((map_zero V.valuation).symm.trans (z ▸ fderivEqAdd))
  have pt' := motiveMulMem pt (t := t) fderivEqAdd
  have c : ∀ f ∈ m.B V A, V.valuation (T.ev (t • s • g • y) f - T.ev y' f) < 1 := fun f r => by
    obtain ⟨f, rfl⟩ := Ψ.surjective f
    refine scaleRootsIffEval V (((T.ev (t • s • g • y) : T.R →+* ℂ).comp Ψ.toRingHom).toAddMonoidHom -
      ((T.ev y' : T.R →+* ℂ).comp Ψ.toRingHom).toAddMonoidHom) (fun j f r h => ?_) f ((constantCoeffEqAdd f).1 r)
    change V.valuation (T.ev (t • s • g • y) (Ψ f) - T.ev y' (Ψ f)) < 1
    rw [mv f (m.valuationBound_12.1 r).1, ← sub_sub_sub_cancel_right _ _ (T.ev y f ^ p ^ e)]
    refine V.valuation.map_sub_lt (lt_of_eq_of_lt ?_ (key j f r h)) (fr f r)
    rw [← one_mul (V.valuation _), ← one_pow j, ← u', ← map_pow, ← map_mul, show T.ev (t • s • g • y) (Ψ f) = _ from S.1.2.1 j f h t _,
      mul_sub, ← mul_assoc, ← mul_pow, show _ * t.1 = _ from mul_div_cancel₀ _ n0, pow_mul]
  have c' := fun f r => (Valuation.map_sub_swap _ _ _).trans_lt (c f r)
  exact ⟨t * s, mul_smul t s (g • y) ▸ ⟨pt', ⟨fun k => aMemO_9 (c' _ (onePoint_3 k)) (pt'.1 k), pt'.2.imp fun d k =>
    ⟨k.1, valuationEqOne_75 (c' _ (m.topBound l.2.1 (m.aevalMemDegree V d))) k.2⟩⟩, c⟩⟩

end PureShimura.HeckeFrobenius.P
