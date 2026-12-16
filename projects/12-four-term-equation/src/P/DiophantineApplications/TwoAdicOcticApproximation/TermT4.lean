import P.DiophantineApplications.TwoAdicOcticApproximation.NonnegativeLtOne

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem powIdentity_895 {B : Type} [CommRing B] (m e f v s t : B) (h : 2 = m ^ 4 * (e * f) ^ 8) : ∃ w,
    (v * (1 + t) + e * s) ^ 8 + (e * f) ^ 8 * (v * (1 + t) + e * s) ^ 4 =
      e ^ 8 * (s ^ 8 + f ^ 8 * v ^ 4 * (1 + m ^ 4 * v ^ 4) * t ^ 4) + v ^ 8 * t ^ 8 + (v ^ 8 + (e * f) ^ 8 * v ^ 4) +
        e ^ 8 * (e * f * w) := by
  obtain ⟨r1, h1⟩ := powIdentity_377 (v * (1 + t)) (e * s)
  obtain ⟨r2, h2⟩ := powIdentity_341 v (v * t)
  obtain ⟨addBound, zMod_4, h3⟩ : ∃ addBound zMod_4, (v * (1 + t) + e * s) ^ 4 = v ^ 4 * t ^ 4 + v ^ 4 + e * addBound + 2 * zMod_4 :=
    ⟨s * (2 * v * (1 + t) + e * s) * ((v * (1 + t) + e * s) ^ 2 + (v * (1 + t)) ^ 2),
      v ^ 4 * (2 * t + 3 * t ^ 2 + 2 * t ^ 3), by ring⟩
  exact ⟨m ^ 4 * f ^ 7 * s * r1 + m ^ 8 * f ^ 8 * (e * f) ^ 7 * r2 + m ^ 4 * f ^ 8 * (e * f) ^ 7 * zMod_4 + f ^ 7 * addBound, by
    linear_combination h1 + h2 + (e * f) ^ 8 * h3 +
      (e * s * r1 + v ^ 8 * t ^ 4 + (2 + m ^ 4 * (e * f) ^ 8) * r2 + (e * f) ^ 8 * zMod_4) * h⟩

theorem submoduleCompletion.ackMembership {κ : Type} [Field κ] {G : submoduleCompletion κ} {t e f c n k₀ s d y y' u u' : κ} (ht : t ∉ G.C) (hf : f ∈ G.C)
    (hc : c ∈ G.C) (hn : n ∈ G.C) (hk₀ : k₀ ∈ G.C) (hs : G.H t 1 s) (hy : G.H t 3 y) (hy' : G.H t 3 y')
    (hu : G.H t 3 u) (hu' : G.H t 3 u') (efImpl : e * f = 0) (mvPolynomialInProof_20 : d ^ 2 = (c ^ 2 * (1 + t) + e * s) * (1 + t))
    (e1 : (s * (1 + t) + f * d * (t + n * (1 + t))) ^ 4 * ((t + n * (1 + t)) * (1 + n * (1 + t))) = t ^ 7 * y + y')
    (e2 : (s ^ 8 + k₀ * t ^ 4) * ((t + n * (1 + t)) * (1 + n * (1 + t))) = t ^ 7 * u + u') :
    ∃ k ∈ G.C, ∃ k' ∈ G.C, (s + f * c * (t + n * (1 + t))) ^ 4 = k * t * (t + (n + n ^ 2) * (1 + t) ^ 2) + k' * (1 + t) ^ 4 ∧
      y = k * (1 + (n + n ^ 2) ^ 2 * t ^ 2) + k' * t * (t + (n + n ^ 2) * (1 + t) ^ 2) ∧
      k₀ = k ^ 2 ∧ k ^ 2 * (n + n ^ 2) ^ 3 = 0 := by
  have two := G.two
  have e3Impl : f * d = f * c * (1 + t) := G.xEqY_15 (by linear_combination f ^ 2 * mvPolynomialInProof_20 + f * s * (1 + t) * efImpl)
  rw [show (t + n * (1 + t)) * (1 + n * (1 + t)) = t + (n + n ^ 2) * (1 + t) ^ 2 by ring] at e1 e2
  have hm : n + n ^ 2 ∈ G.C := add_mem hn (pow_mem hn 2)
  generalize n + n ^ 2 = m at *
  obtain ⟨k, hk, k', hk', e4, e5⟩ := submoduleCompletion.expLeY (x := (s + f * c * (t + n * (1 + t))) ^ 4) ht hm (by hh) hy hy'
    (by rw [← e1, e3Impl]; ring)
  refine ⟨k, hk, k', hk', e4, e5, ?_⟩
  obtain ⟨a, ha, b, hb, e6⟩ : ∃ a ∈ G.C, ∃ b ∈ G.C, s ^ 4 = k * t * (t + m * (1 + t) ^ 2) + a * t ^ 4 + b :=
    ⟨k' + (f * c * (1 + n)) ^ 4, add_mem hk' (pow_mem (mul_mem (mul_mem hf hc) (add_mem (one_mem _) hn)) 4),
      k' + (f * c * n) ^ 4, add_mem hk' (pow_mem (mul_mem (mul_mem hf hc) hn) 4), by c2 two, e4⟩
  have hw : k ^ 2 * (m + m ^ 3) + k₀ * m ∈ G.C :=
    add_mem (mul_mem (pow_mem hk 2) (add_mem hm (pow_mem hm 3))) (mul_mem hk₀ hm)
  obtain ⟨b1Impl, b2Impl, -⟩ := submoduleCompletion.adjoinEqTop ht hw (add_mem (pow_mem hk 2) hk₀) hw (submoduleCompletion.expLeNorm
    (y := u + a ^ 2 * t * (t + m * (1 + t) ^ 2) + k ^ 2 * (m ^ 2 + m ^ 3 * t))
    (y' := u' + b ^ 2 * (t + m * (1 + t) ^ 2) + k ^ 2 * (m ^ 2 * t ^ 3 + m ^ 3 * t ^ 2)) ht (by hh) (by hh) (by hh)
    (by rw [show s ^ 8 = (s ^ 4) ^ 2 by ring, e6] at e2; c2 two, e2))
  exact ⟨by c2 two, b2Impl, by c2 two, b1Impl + m * b2Impl⟩
theorem submoduleCompletion.powEqOne_70 {κ : Type} [Field κ] {G : submoduleCompletion κ} {t m : κ} (hm : m ∈ G.C) (d : G.D) (h : G.v d (1 + t) < 1) :
    G.v d (t * (t + m * (1 + t) ^ 2)) = 1 := by
  have h1 : G.v d t ≤ 1 := by simpa using Valuation.map_sub_le _ h.le (map_one (G.v d)).le
  rw [show t * (t + m * (1 + t) ^ 2) = 1 + (1 + t) * ((1 + t) * (1 + m * t)) by c2 G.two, G.two]
  refine Valuation.map_one_add_of_lt _ ?_
  rw [map_mul, map_mul]
  refine mul_lt_one_of_lt_of_le h (mul_le_one' h.le (Valuation.map_add_le _ (map_one _).le ?_))
  rw [map_mul]; exact mul_le_one' (G.const d m hm) h1

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
local notation "T" => sumIffAeval K t
theorem matrixInProof_2.ackMembership {C : RealDepData K t} {μ φ a δ n : subringInProof_32 K t} (N : matrixInProof_2 C μ φ a δ) (hφ : pairedWronskianRatio φ < 1) (ha : ¬ pairedWronskianRatio a < 1) (hn : addSubgroupLam n)
    (hσ : pairedWronskianRatio (μ * a - n * (1 + T)) < 1) (h : n = 0 ∧ pairedWronskianRatio μ < 1 ∨ pairedWronskianRatio n = 1 ∧ pairedWronskianRatio (1 + n) = 1) : pairedWronskianRatio μ < 1 ∧ ∃ v c g s, addSubgroupLam v ∧
      addSubgroupLam c ∧ addSubgroupLam g ∧ pairedWronskianRatio v = 1 ∧ a = (v - φ * (c + g)) * T + (v - φ * g) + φ * s ∧ pairedWronskianRatio (s ^ 2 - v * T) < 1 := by
  have ga := N.ga
  have gp := C.gp
  have twoInProof := N.twoInProof
  obtain ⟨v, comapIffValuation, -, ho⟩ := C.nonnegativeLtOne_2 (f := 1 + T) (by gg) (fun R v => by
    rw [map_add, map_one]; exact submoduleCompletion.inrNeZero_2 (R.submoduleMembership_4 v)) ga
  obtain ⟨e, f, s, ce, cf, valuationLtIsAlgebraic, singleIdentity, rfl, hf⟩ : ∃ e f s, addSubgroupLam e ∧ addSubgroupLam f ∧ subgroupEquiv 1 s ∧ a - v * (1 + T) = e * s ∧ φ = e * f ∧
      (f = 1 ∨ pairedWronskianRatio f < 1 ∧ ¬ pairedWronskianRatio s < 1) := by
    rcases le_or_gt (pairedWronskianRatio (a - v * (1 + T))) (pairedWronskianRatio φ) with b | b
    · obtain ⟨s, mvPolynomialSubring, -, valuationLtIsAlgebraic⟩ := N.twoInProof_2.mulIdentity_10 b
      exact ⟨φ, 1, s, N.twoInProof_2, addSubgroupLam.ackMembership, valuationLtIsAlgebraic 1 (by gg), mvPolynomialSubring, (mul_one _).symm, Or.inl rfl⟩
    · obtain ⟨e, ce, he⟩ := nonnegativeIdentity_4 (a - v * (1 + T))
      obtain ⟨s, mvPolynomialSubring, -, valuationLtIsAlgebraic⟩ := ce.mulIdentity_10 he.ge
      obtain ⟨f, efImpl, cf, -⟩ := ce.mulIdentity_10 (b.le.trans he.ge)
      exact ⟨e, f, s, ce, cf N.twoInProof_2, valuationLtIsAlgebraic 1 (by gg), mvPolynomialSubring, efImpl, Or.inr ⟨ce.nonnegativeLtOne (((congrArg pairedWronskianRatio efImpl.symm).trans_lt b).trans_eq he.symm),
        fun z => (ce.valuationStrictBound_2 (nonnegativeNeZero (((isOfFinOrderLeSpan _).trans_lt b).trans_eq he.symm)) z).ne ((congrArg pairedWronskianRatio mvPolynomialSubring.symm).trans he.symm)⟩⟩
  have e0 : e ≠ 0 := left_ne_zero_of_mul N.toOverBaseChange
  have smImpl : ∀ (k : ℕ) (x w : subringInProof_32 K t), x = e ^ k * (e * f * w) → pairedWronskianRatio x < pairedWronskianRatio (e ^ k) := fun k x w hx =>
    (congrArg pairedWronskianRatio hx).trans_lt ((ce.pow k).valuationStrictBound_2 (pow_ne_zero k e0) ((nonnegativeBound _ _).trans_lt hφ))
  obtain ⟨c, cc, rfl⟩ := comapIffValuation.pNeNatDegree two_pos
  obtain rfl : a = c ^ 2 * (1 + T) + e * s := by linear_combination singleIdentity
  obtain ⟨w, hw⟩ := powIdentity_895 μ e f (c ^ 2) s T N.two
  obtain ⟨u, u', isUnitDet_2, hLogMax, e2⟩ := N.logMax_2 (s := (s ^ 8 + f ^ 8 * (c ^ 2) ^ 4 * (1 + μ ^ 4 * (c ^ 2) ^ 4) * T ^ 4) * C.p)
    (y := (c ^ 2) ^ 8 * T * C.p) (y' := ((c ^ 2) ^ 8 + (e * f) ^ 8 * (c ^ 2) ^ 4) * C.p) (ce.pow 8)
    (smImpl 8 _ (f ^ 8 * (e * f) ^ 7 * μ ^ 2) (by ring)) (by gg) (by gg) (smImpl 8 _ (w * C.p) (by rw [hw]; ring))
  obtain ⟨R, ⟨o, addBoundMinpolyIdentity, hs, hu, hu'⟩, y, y', hy, hy', e1⟩ := N.affineHeightGt [(1, s), (3, u), (3, u')]
    (s := (s * (1 + T) + f * δ * (T + μ * (c ^ 2 * (1 + T) + e * s))) ^ 4 * C.p) (y₀ := c ^ 8 * T * C.p)
    (y₁ := c ^ 8 * C.p) ⟨valuationLtIsAlgebraic, isUnitDet_2, hLogMax⟩ (ce.pow 4) (smImpl 4 _ (f ^ 4 * (e * f) ^ 3 * μ ^ 2) (by ring)) (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := tailGt (K := K) (t := t) (nonnegativePos (pow_ne_zero 4 e0))
      have two := (hψ 2).2 (smImpl 4 _ (f ^ 4 * (e * f) ^ 3 * μ ^ 4) (by linear_combination N.two))
      rw [← hψ]
      generalize T + μ * (c ^ 2 * (1 + T) + e * s) = x
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at two ⊢
      c2 two, two)
  obtain ⟨r, hr⟩ := N.distBound_4
  have mvPolynomialInProof : addSubgroupLam (f ^ 8 * (c ^ 2) ^ 4 * (1 + μ ^ 4 * (c ^ 2) ^ 4)) := by cn
  have efImpl := fun v => (map_mul _ _ _).symm.trans (R.z hφ v)
  have mvPolynomialSubring : ∀ v, R.ρ v μ * (R.ρ v c ^ 2 * (1 + R.T v) + R.ρ v e * R.ρ v s) = R.ρ v n * (1 + R.T v) := fun v => by
    have := R.z hσ v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    exact sub_eq_zero.1 this
  have maxWronskianRatio : ∀ v, R.ρ v C.p = (R.T v + R.ρ v n * (1 + R.T v)) * (1 + R.ρ v n * (1 + R.T v)) := fun v => by
    have := R.z C.speed v
    rw [N.hx, N.hz] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [efImpl v, zero_mul, add_zero, mvPolynomialSubring v] at this
    exact sub_eq_zero.1 this
  choose k hk k' hk' e4 e5 e6 e7Impl using fun v => submoduleCompletion.ackMembership (d := R.ρ v δ) (R.submoduleMembership_4 v) (KillingFormToSubmoduleCondition.comapIdentity cf v) (KillingFormToSubmoduleCondition.comapIdentity cc v) (KillingFormToSubmoduleCondition.comapIdentity hn v)
    (KillingFormToSubmoduleCondition.comapIdentity mvPolynomialInProof v) (hs.1 v) (hy.1 v) (hy'.1 v) (hu.1 v) (hu'.1 v) (efImpl v) (by
      have := congrArg (R.ρ v) hr
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
      rw [efImpl v, zero_pow (by norm_num), zero_mul, zero_mul, zero_mul, zero_mul, add_zero] at this
      exact sub_eq_zero.1 (pow_eq_zero_iff four_ne_zero |>.1 this)) (by
      have := e1 v
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
      rwa [mvPolynomialSubring v, maxWronskianRatio v] at this) (by
      have := e2 R v
      rw [map_mul, map_add, map_mul, map_pow, map_pow, maxWronskianRatio v] at this
      exact this)
  have key : ∀ j, addSubgroupLam j → (∀ v, k v = R.ρ v j) → ∃ g, addSubgroupLam g ∧ ∀ v, k' v = R.ρ v g ^ 4 := fun j cjImpl hj => by
    have hs' : R.ValuationCondition 1 fun v => R.ρ v s := hs
    have hValuationConditionIdentity_3 : R.ValuationCondition 1 fun v => R.T v := addBoundMinpolyIdentity
    have o' : R.ValuationCondition 0 fun _ => 1 := (KillingFormToSubmoduleCondition.ValuationCondition.distBound_5 addSubgroupLam.ackMembership).congr fun v => (map_one _).symm
    have hy1 : R.ValuationCondition 3 fun v => y v := hy
    obtain ⟨g, cg, hg⟩ := KillingFormToSubmoduleCondition.existsLtOrGeValuation (j := 3) (k := 4)
      (y := fun v => R.T v * (R.T v + (R.ρ v n + R.ρ v n ^ 2) * (1 + R.T v) ^ 2)) o addBoundMinpolyIdentity hk' 0 0 (by valuationLtOne o)
      (fun v d b => submoduleCompletion.powEqOne_70 (add_mem (KillingFormToSubmoduleCondition.comapIdentity hn v) (pow_mem (KillingFormToSubmoduleCondition.comapIdentity hn v) 2)) d b)
      (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => y v + R.ρ v j * (1 + (R.ρ v n + R.ρ v n ^ 2) ^ 2 * R.T v ^ 2)) (by valuationLtOne o)
        fun v => by rw [← hj v]; c2 (R.G v).two, e5 v)
      (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => (R.ρ v s + R.ρ v f * R.ρ v c * (R.T v + R.ρ v n * (1 + R.T v))) ^ 4 +
        R.ρ v j * R.T v * (R.T v + (R.ρ v n + R.ρ v n ^ 2) * (1 + R.T v) ^ 2)) (by valuationLtOne o)
        fun v => by rw [← hj v]; c2 (R.G v).two, e4 v)
    obtain ⟨g', cg', rfl⟩ := cg.pNeNatDegree four_pos
    exact ⟨g', cg', fun v => by rw [hg v, map_pow]⟩
  rcases hf with rfl | ⟨hf, hs1⟩
  · simp only [mul_one, map_one, one_mul, one_pow] at *
    have notBallCountable : pairedWronskianRatio (c ^ 2) = 1 := le_antisymm (succGt _) (le_of_not_gt fun b =>
      ha (nonnegativeLtR ((nonnegativeBound _ _).trans_lt b) ((nonnegativeBound _ _).trans_lt hφ)))
    rcases h with ⟨rfl, hμ⟩ | ⟨h1, h2⟩
    · have algebraMapIdentity_6 : ∀ v, k v = R.ρ v (c ^ 4) := fun v => (R.G v).xEqY_15 (by
        rw [← e6 v]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
        rw [R.z hμ v]; ring)
      obtain ⟨g, cg, hg⟩ := key _ (cc.pow 4) algebraMapIdentity_6
      refine ⟨hμ, c ^ 2, c, g, s + c * T + g * (1 + T), comapIffValuation, cc, cg, notBallCountable, by ring, (R.ker _).2 fun v => ?_⟩
      have := e4 v
      rw [hg v, algebraMapIdentity_6 v] at this
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
      exact sub_eq_zero.2 ((R.G v).xEqY_15 (by c2 (R.G v).two, this))
    · exfalso
      have b1Impl := R.nz hn h1 R.root
      have b2Impl := R.nz (addSubgroupLam.ackMembership.add hn) h2 R.root
      have b3Impl := R.nz comapIffValuation notBallCountable R.root
      have b4Impl := mvPolynomialSubring R.root
      rw [efImpl, zero_mul, add_zero, ← mul_assoc] at b4Impl
      have pointSubmoduleLePow := mul_right_cancel₀ (submoduleCompletion.inrNeZero_2 (R.submoduleMembership_4 R.root)) b4Impl
      have phiInProof := e7Impl R.root
      rw [← e6] at phiInProof
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at b2Impl b3Impl phiInProof
      refine mul_ne_zero (pow_ne_zero 4 b3Impl) (mul_ne_zero (pow_ne_zero 7 b2Impl) (pow_ne_zero 3 b1Impl)) ?_
      rw [← mul_pow (R.ρ R.root μ), pointSubmoduleLePow] at phiInProof
      c2 (R.G R.root).two, phiInProof
  · have algebraMapIdentity_6 : ∀ v, k v = R.ρ v 0 := fun v => (R.G v).xEqY_15 (by
      rw [← e6 v]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      rw [R.z hf v]; ring)
    obtain ⟨g, cg, hg⟩ := key _ addSubgroupLam.aevalIff algebraMapIdentity_6
    refine (hs1 (ho e s g ce e0 singleIdentity cg ((R.ker _).2 fun v => ?_))).elim
    have := e4 v
    rw [hg v, algebraMapIdentity_6 v, R.z hf v] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.2 ((R.G v).xEqY_15 ((R.G v).xEqY_15 (by linear_combination this)))

end Arithmetic.TwoAdicEighthPowers
