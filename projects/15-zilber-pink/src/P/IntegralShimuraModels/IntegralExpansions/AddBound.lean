import P.IntegralShimuraModels.IntegralExpansions.CanImageUnion

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.IntegralExpansions.P
open MvPowerSeries PureShimura.GradedRingModels
open PureShimura.GradedRingModels.subgroupInProof hiding X ext

theorem mvPolynomialIffMatrix {Ω σ : Type} [Field Ω] [CharZero Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N : ℕ} {π : Ω} (d : TotalDegreeTopCondition K L N)
    (h : LieSubtypeCondition K w π) {Θ : Ω →+* MvPowerSeries σ Ω} (c0 : ∀ y, constantCoeff (Θ y) = y) (cs : Θ π = C π)
    (k : ∀ μ, ∀ a ∈ K, a ∈ w → coeff μ (Θ a) ∈ w) (e : ∀ y ∈ L, y ∈ w → ∃ a ∈ K, w.valuation (y - a) ≤ w.valuation π)
    (μ : σ →₀ ℕ) : ∀ y ∈ L, y ∈ w → coeff μ (Θ y) ∈ w := by
  induction μ using WellFoundedLT.induction with
  | ind μ ih =>
    obtain rfl | valueNeZero_2 := eq_or_ne μ 0
    · exact fun y _ b => by rwa [coeff_zero_eq_constantCoeff_apply, c0]
    obtain ⟨n, hn⟩ := isBoundedAtImInftyGtModularForm Ω K L w π N d h (.mk' (fun y => coeff μ (Θ y)) fun x y => by simp only [map_add])
      (fun a x b y z u => coeffIdentity_21 c0 w.toSubring valueNeZero_2 (fun ν l => ih ν l a x z) fun ν l => ih ν l b y u) (k μ)
    induction n with
    | zero => simpa using hn
    | succ n ih' =>
      refine ih' fun y a b => ?_
      obtain ⟨c, c1, c2⟩ := e y a b
      have := add_mem (mul_mem (pow_mem (constantCoeffIff h.2.2.1) n) (k μ c c1 (sub_sub_cancel y c ▸ sub_mem b (constantCoeffIff (c2.trans_lt h.2.2.1)))))
        (hn _ (div_mem (sub_mem a (d.1 c1)) (d.1 h.1)) (natDegreeBound c2))
      rwa [pow_succ, mul_assoc, ← mul_add, AddMonoidHom.mk'_apply, ← coeff_C_mul, ← cs, ← map_mul, mul_div_cancel₀ _ h.2.1,
        ← map_add, ← map_add, add_sub_cancel] at this

variable {T : subgroupInProof} {m m' : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p : ℕ} {w : ValuationSubring T.Ω} {Φ : T.R ≃ₐ[AlgebraicNumbersImpl] T.R}
theorem isIntegralInProof_101 (h : ∀ i, IsIntegral (m'.A V ⊤) (Φ (m.z i))) {f : T.R} (a : f ∈ m.A V ⊤) : IsIntegral (m'.A V ⊤) (Φ f) :=
  m.powBoundInProof_5 (S := (integralClosure (m'.A V ⊤) T.R).toSubring.comap (Φ : T.R →+* T.R)) (fun c k => show IsIntegral _ (Φ _) by
    rw [Φ.commutes]; exact isIntegral_algebraMap (x := (⟨_, m'.supportedMembership k⟩ : m'.A V ⊤))) h a

theorem idealMemAdjoin (normedFieldEqNorm : cardOnePoint) (le : SubringSubCondition) : IsOfFinAddOrderLinearIndependent := by
  intro T m m' V p s g Φ ⟨⟨_, G, G', _⟩, ⟨b, _⟩, _⟩ int f hf H x I τ ⟨h, ⟨c, hc, u⟩, t⟩ h' μ
  obtain ⟨Θ, θ⟩ := polynomialMvPolynomial T m V p G c hc I (hNeInProof u).2
  obtain ⟨N, g₀, e, -⟩ := θ.reg f μ
  obtain ⟨j, hj⟩ := ((normedFieldEqNorm T m' V p G').2.1 (Φ.symm g₀)).1
  obtain ⟨M, hM⟩ := ((normedFieldEqNorm T m' V p G').2.1 _).2.2 (isIntegralInProof_101 int (arithmeticMemR G c I))
  have := m'.xMemO (T.ev (s • g • x) : T.R →+* ℂ) V (m'.vMembership h'.1) (((normedFieldEqNorm T m' V p G').2.1
    (Φ.symm (prodMemF m c I ^ (M * j) * g₀))).2.1 fun w' u' => by
      by_cases q : w'.valuation (T.ι (Φ.symm (m.z (I 0)))) < 1
      · have := mul_mem (pow_mem (natDegreeBound ((map_pow _ _ M).trans_le (hM w' u' (by
          rw [prodMemF, mul_left_comm, map_mul, map_mul]
          exact small q (u'.int (isIntegralInProof_101 int (mul_mem (m.aevalMemDegree V c) (topMembership G I)))))))) j) (u'.int hj)
        simp only [map_mul, map_pow, map_natCast, div_pow, ← mul_assoc, pow_mul] at this ⊢
        rwa [div_mul_cancel₀ _ (pow_ne_zero j (Nat.cast_ne_zero.2 G.1.ne_zero))] at this
      obtain ⟨v, submoduleInProof_37, logLeNatAbs⟩ := H (bkImpl Φ.symm w') ((wIdentity_22 (Φ := Φ.symm) (w := w')).symm ▸ u')
        ⟨_, (le1Impl (iffIffValuation.2 (u'.int (int _)))).eq_of_not_lt (mt valuationIff_17.1 q)⟩
      rw [← iffIffValuation, map_mul, ← e]
      generalize bkImpl Φ.symm w' = w at v submoduleInProof_37 logLeNatAbs
      have hw := fun n => (v ⟨_, pow_mem (arithmeticMemR G c I) n⟩).1
      obtain ⟨K, π, ⟨⟨d, q⟩, logLeNatAbs⟩, submoduleZMod_8⟩ := le.1 T V p _ G.1 (inrLeValuation G) (submoduleGt_36 (le.2 T m V p G _ (comapMembership_3 (m' := m') g) (zzImpl m' Φ) (by
        rintro _ ⟨i, rfl⟩ γ q; exact subEqZeroMatrixMembershipEq b q (m'.fMembership_2 i)) (Set.finite_range _)) logLeNatAbs) 1 _ _ fun _ => hf
      refine mul_mem (hw _) (mul_mem (hw _) (mvPolynomialIffMatrix d (q w v).1 θ.c0 (θ.cs π) (fun ν y y1Impl y2 => ?_) logLeNatAbs μ _ (submoduleZMod_8 0) submoduleInProof_37))
      have uniformPointsSucc : ∀ ν (a : m.A V ⊤), coeff ν (Θ (T.ι a.1)) ∈ w := fun ν a => by
        obtain ⟨N, g, e, q⟩ := θ.reg a ν
        exact aInProof (a := T.ι (prodMemF m c I ^ N)) (by
          rw [map_pow, map_pow, v.mvPolynomialIdentity (a := ⟨_, arithmeticMemR G c I⟩) fun n => (valuationLtOne_48 h.1 n).ne u, one_pow]) (e ▸ (v ⟨g, q a.2⟩).1)
      obtain ⟨a, a', b1Impl, b2Impl⟩ := (q w v).2 y y1Impl y2
      induction ν using WellFoundedLT.induction with
      | ind ν ih =>
        obtain rfl | hValuePos_28 := eq_or_ne ν 0
        · rwa [coeff_zero_eq_constantCoeff_apply, θ.c0]
        have := coeffIdentity_21 θ.c0 w.toSubring hValuePos_28 ih fun ν _ => uniformPointsSucc ν a'
        rw [b2Impl] at this
        exact aInProof (v.mvPolynomialIdentity b1Impl) (sub_sub_cancel _ (T.ι a'.1 * _) ▸ sub_mem (sub_mem (uniformPointsSucc ν a) (mul_mem y2 (uniformPointsSucc ν a'))) this))
  rw [RingHom.coe_coe, ← b, Φ.apply_symm_apply, map_mul, ← coeffIdentity_91 G hc (hNeInProof u).1 θ t _ _ _ _ e, ← mul_assoc] at this
  exact aInProof (by simp [u]) this

end PureShimura.IntegralExpansions.P
namespace PureShimura.IntegralExpansions.P
open Polynomial PureShimura.GradedRingModels
open PureShimura.GradedRingModels.subgroupInProof hiding X ext
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p : ℕ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {a : m.A V ⊤} {j l : ℕ} {y y' : κ}
theorem coeffIdentity_296 (r : m.A V ⊤ →+* κ) : ∃ γ : m.A V ⊤ →+* κ[X], ∀ a n, (γ a).coeff n = r ⟨_, m.gamMemTop a.2 n⟩ := by
  have i := map_injective (m.A V ⊤).subtype Subtype.val_injective
  choose P e using fun a : m.A V ⊤ => (lifts_iff_coeff_lifts (f := (m.A V ⊤).subtype) (T.gam a.1)).2 fun n => ⟨⟨_, m.gamMemTop a.2 n⟩, rfl⟩
  replace e : ∀ a, (P a).map (m.A V ⊤).subtype = T.gam a.1 := e
  exact ⟨(mapRingHom r).comp ⟨⟨⟨P, i (by simp [e])⟩, fun a b => i (by simp [e])⟩, i (by simp [e]), fun a b => i (by simp [e])⟩,
    fun a n => (coeff_map _ n).trans (congrArg r (Subtype.ext ((coeff_map _ n).symm.trans (congrArg (·.coeff n) (e a)))))⟩
def addBound_74 (r : m.A V ⊤ →+* κ) : m.A V ⊤ →+* κ[X] := (coeffIdentity_296 r).choose
theorem addBoundIdentity_6 (a : m.A V ⊤) (n : ℕ) : (addBound_74 r a).coeff n = r ⟨_, m.gamMemTop a.2 n⟩ := (coeffIdentity_296 r).choose_spec a n
theorem addBoundEqMonomial (h : T.matrixInProof_16 j a.1) : addBound_74 r a = monomial j (r a) := Polynomial.ext fun n => by
  rw [addBoundIdentity_6, coeff_monomial, ← map_zero r, ← apply_ite r]
  exact congrArg r (Subtype.ext (by rw [apply_ite Subtype.val]; exact (congrArg (·.coeff n) (gamEqMonomial h)).trans coeff_monomial))
theorem powBoundEqLocusEq {S : Type} [Ring S] {f g : m.A V ⊤ →+* S} (c : ∀ a, a.1 ∈ T.coeffEqSupport V ⊤ → f a = g a) (z : ∀ i, f (onePointSubfield m V i) = g (onePointSubfield m V i))
    (a : m.A V ⊤) : f a = g a := by
  obtain ⟨b, h, e⟩ := m.powBoundInProof_5 (S := (f.eqLocus g).map (m.A V ⊤).subtype) (fun b k => ⟨⟨_, m.supportedMembership k⟩, c _ ⟨b, ⟨k, trivial⟩, rfl⟩, rfl⟩)
    (fun i => ⟨_, z i, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ h
theorem valueEqZero_43 (h : a.1 ∈ T.coeffEqSupport V ⊤) : T.matrixInProof_16 0 a.1 := h.elim fun c e => e.2 ▸ matrixAlgebraMap c
theorem addBoundIdentity_2 (a : m.A V ⊤) : (addBound_74 r a).eval 1 = r a := powBoundEqLocusEq (f := (evalRingHom 1).comp (addBound_74 r))
  (fun a h => by simp [addBoundEqMonomial (valueEqZero_43 h)]) (fun i => by simp [addBoundEqMonomial (a := onePointSubfield m V i) (m.z1Impl i)]) a
variable (R : mvPowerSeries r)
include R
theorem addBoundIdentity_3 {a b : m.A V ⊤} (h : r a = r b) : addBound_74 r a = addBound_74 r b := by
  have : m.aevalIdentity_2 V ⊤ ≤ RingHom.ker (addBound_74 r) := Ideal.span_le.2 fun a ⟨c, l, e⟩ => show addBound_74 r a = 0 by
    rw [addBoundEqMonomial (e ▸ matrixAlgebraMap c), (R.1 a).2 (AlgebraicNumbersMatrixIntermediate.aMemAevalIdentity l a e), map_zero]
  exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans (this ((R.1 _).1 (by rw [map_sub, h, sub_self]))))
theorem addBoundEqMonomial_2 : mvPowerSeries_7 r j y ↔ ∀ a a', y * r a' = r a → addBound_74 r a = monomial j y * addBound_74 r a' := by
  refine ⟨fun ⟨d, b, b', h1, h2, h3, h4⟩ a a' e => mul_left_cancel₀ (a := monomial d (r b')) (by simpa) ?_, fun h => ?_⟩
  · rw [← mul_assoc, monomial_mul_monomial, mul_comm _ y, h4, ← addBoundEqMonomial h1, ← addBoundEqMonomial h2, ← map_mul, ← map_mul]
    exact addBoundIdentity_3 R (by rw [map_mul, map_mul, ← e, ← h4]; ring)
  · obtain ⟨a, a', z, e⟩ := mvPolynomialEqEval R y
    obtain ⟨d, k⟩ := not_forall.1 (mt Polynomial.ext (show addBound_74 r a' ≠ 0 from fun q => z (by rw [← addBoundIdentity_2, q, eval_zero])))
    exact ⟨d, ⟨_, m.gamMemTop a.2 (d + j)⟩, ⟨_, m.gamMemTop a'.2 d⟩, matrixGam _ _, matrixGam _ _, addBoundIdentity_6 (r := r) a' d ▸ k, by
      rw [← addBoundIdentity_6, ← addBoundIdentity_6, h a a' e, coeff_monomial_mul]⟩
theorem mulLeftCancelAddBound {a a'} (z : r a' ≠ 0) (e : y * r a' = r a) (h : addBound_74 r a = monomial j y * addBound_74 r a') : mvPowerSeries_7 r j y :=
  (addBoundEqMonomial_2 R).2 fun b b' e' => mul_left_cancel₀ (show addBound_74 r a' ≠ 0 from fun q => z (by rw [← addBoundIdentity_2, q, eval_zero])) (by
    rw [← mul_assoc, mul_comm (addBound_74 r a') (monomial j y), ← h, ← map_mul, ← map_mul]
    exact addBoundIdentity_3 R (by rw [map_mul, map_mul, ← e, ← e']; ring))
theorem iffMapNeZeroIffMulIdentity (G : TwoFamGenSymData m V p) : ∃ i, r (onePointSubfield m V i) ≠ 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨x, h⟩ := g.aevalIdentity_3
  exact (valuationEqOne_33 h).imp fun i e z => (valuationLtOne_48 h.1 ((R.1 _).1 z)).ne e
theorem infiniteOfInjective_4 (G : TwoFamGenSymData m V p) {N : ℕ} (c : ℕ → m.A V ⊤) (h : ∀ i, T.matrixInProof_16 (N - i) (c i).1) (z : ∃ i ≤ N, r (c i) ≠ 0)
    (e : ∑ i ∈ Finset.range (N + 1), r (c i) * y ^ i = 0) : mvPowerSeries_7 r 1 y := by
  classical
  obtain ⟨i, hi⟩ := iffMapNeZeroIffMulIdentity R G
  have : Infinite κ := .of_injective (fun n : ℕ => r (onePointSubfield m V i ^ n)) fun a b e => by
    have := congrArg natDegree (addBoundIdentity_3 R e)
    simpa [addBoundEqMonomial (a := onePointSubfield m V i) (m.z1Impl i), hi] using this
  obtain ⟨a, a', z', q⟩ := mvPolynomialEqEval R y
  have LatticeSubmoduleCondition : (∑ i ∈ Finset.range (N + 1), monomial i (r (c i))) ≠ 0 := z.elim fun i k n => k.2 (by
    simpa [coeff_monomial, k.1] using congrArg (·.coeff i) n)
  have k := addBoundIdentity_3 R (a := ∑ i ∈ Finset.range (N + 1), c i * a ^ i * a' ^ (N - i)) (b := 0) (by
    rw [map_zero, ← zero_mul (r a' ^ N), ← e, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i k => ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← q, mul_pow, mul_assoc, mul_assoc, mul_assoc, pow_mul_pow_sub _ (Finset.mem_range_succ_iff.1 k)])
  have v0 : X * addBound_74 r a' ≠ 0 := mul_ne_zero X_ne_zero fun q => z' (by rw [← addBoundIdentity_2, q, eval_zero])
  obtain ⟨ρ, -, t⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 (Polynomial.funext (q := 0) (p := X * addBound_74 r a' *
    ∏ ρ ∈ (∑ i ∈ Finset.range (N + 1), monomial i (r (c i))).roots.toFinset, (addBound_74 r a - C ρ * (X * addBound_74 r a'))) fun t => by
      rw [eval_mul, eval_zero, mul_eq_zero, or_iff_not_imp_left, eval_prod]
      refine fun n => Finset.prod_eq_zero (i := (addBound_74 r a).eval t / (X * addBound_74 r a').eval t) (Multiset.mem_toFinset.2
        ((mem_roots LatticeSubmoduleCondition).2 (mul_right_cancel₀ (pow_ne_zero N n) (.trans ?_ ((congrArg (eval t) k).trans (by simp))))))
        (by rw [eval_sub, eval_C_mul, div_mul_cancel₀ _ n, sub_self])
      rw [map_sum, eval_finsetSum, eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i k => ?_
      rw [← pow_mul_pow_sub _ (Finset.mem_range_succ_iff.1 k), eval_monomial, mul_assoc, ← mul_assoc (_ ^ i), ← mul_pow,
        div_mul_cancel₀ _ n]
      simp [addBoundEqMonomial (h i)]
      ring)).resolve_left v0)
  rw [sub_eq_zero] at t
  obtain rfl : y = ρ := mul_right_cancel₀ z' (q.trans (by simpa [addBoundIdentity_2] using congrArg (eval 1) t))
  exact mulLeftCancelAddBound R z' q (by rw [t, ← mul_assoc, C_mul_X_eq_monomial])

end PureShimura.IntegralExpansions.P
