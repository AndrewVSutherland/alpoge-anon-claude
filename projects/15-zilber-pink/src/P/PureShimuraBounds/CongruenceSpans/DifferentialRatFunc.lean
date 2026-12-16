import P.IntegralShimuraModels.IntegralExpansions.CanSubtype

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.IntegralExpansions.P
open PureShimura.GradedRingModels Matrix Polynomial
open PureShimura.GradedRingModels.subgroupInProof hiding X ext

variable {T : subgroupInProof} {m m' : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p j l : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'} {y y' : κ}
theorem zeroAddAddAddAddComm {a : m.A V ⊤} (h : T.matrixInProof_16 j a.1) : mvPowerSeries_7 r j (r a) := ⟨0, a, 1, (zero_add j).symm ▸ h, fun s x => by simp, by simp, by simp⟩
theorem addAddAddCommMapMul (h : mvPowerSeries_7 r j y) (h' : mvPowerSeries_7 r l y') : mvPowerSeries_7 r (j + l) (y * y') := by
  obtain ⟨⟨d, a, b, a1, a2, a3, a4Impl⟩, d', a', b', b1Impl, b2Impl, b3Impl, b4Impl⟩ := h, h'
  exact ⟨d + d', a * a', b * b', add_add_add_comm d j d' l ▸ totalDegreeLeC a1 b1Impl, totalDegreeLeC a2 b2Impl, by simp [a3, b3Impl], by
    rw [map_mul, map_mul, ← a4Impl, ← b4Impl]; ring⟩
theorem subringCoeAdd (h : mvPowerSeries_7 r j y) (h' : mvPowerSeries_7 r j y') : mvPowerSeries_7 r j (y + y') := by
  obtain ⟨⟨d, a, b, a1, a2, a3, a4Impl⟩, d', a', b', b1Impl, b2Impl, b3Impl, b4Impl⟩ := h, h'
  exact ⟨d + d', a * b' + b * a', b * b', fun s x => by
    simp only [Subring.coe_add, Subring.coe_mul, map_add, map_mul, a1 s x, a2 s x, b1Impl s x, b2Impl s x]; ring, totalDegreeLeC a2 b2Impl,
    by simp [a3, b3Impl], by simp only [map_add, map_mul, ← a4Impl, ← b4Impl]; ring⟩
theorem mapIntCastEqOrNe (n : ℤ) : mvPowerSeries_7 r 0 n := map_intCast r n ▸ zeroAddAddAddAddComm fun s x => by simp
theorem eqOrNeDivZero (h : mvPowerSeries_7 r (l + j) y) (h' : mvPowerSeries_7 r l y') : mvPowerSeries_7 r j (y / y') := by
  obtain rfl | z := eq_or_ne y' 0
  · rw [div_zero, ← map_zero r]
    exact zeroAddAddAddAddComm fun s x => by simp
  obtain ⟨⟨d, a, b, a1, a2, a3, a4Impl⟩, d', a', b', b1Impl, b2Impl, b3Impl, b4Impl⟩ := h, h'
  exact ⟨d + (d' + l), a * b', b * a', (show d + (l + j) + d' = d + (d' + l) + j by ring) ▸ totalDegreeLeC a1 b2Impl, totalDegreeLeC a2 b1Impl,
    by simp [a3, ← b4Impl, b3Impl, z], by rw [map_mul, map_mul, ← a4Impl, ← b4Impl]; field_simp⟩
theorem recPowSucc (h : mvPowerSeries_7 r j y) (n : ℕ) : mvPowerSeries_7 r (j * n) (y ^ n) :=
  n.rec (by simpa using mapIntCastEqOrNe 1) fun n ih => by rw [pow_succ]; exact addAddAddCommMapMul ih h
theorem detInProof_12 {n : ℕ} {A : Matrix (Fin n) (Fin n) κ} (h : ∀ i j, mvPowerSeries_7 r 0 (A i j)) : mvPowerSeries_7 r 0 A.det := by
  rw [det_apply']
  exact Finset.sum_induction _ _ (fun _ _ => subringCoeAdd) (by simpa using mapIntCastEqOrNe 0) fun σ _ => addAddAddCommMapMul (mapIntCastEqOrNe _)
    (Finset.prod_induction _ (mvPowerSeries_7 r 0) (fun _ _ => addAddAddCommMapMul) (by simpa using mapIntCastEqOrNe 1) fun i _ => h _ _)

theorem matrixInProof_580 {f g : T.R} (h : T.matrixInProof_16 (l + j) (f * g)) (h' : T.matrixInProof_16 l g) (z : g ≠ 0) : T.matrixInProof_16 j f := fun s x => by
  have : T.gam f = monomial j f := mul_right_cancel₀ (b := monomial l g) (by simpa) (by
    rw [monomial_mul_monomial, add_comm, ← gamEqMonomial h, ← gamEqMonomial h', map_mul])
  exact (gamIdentity_3 f x s).symm.trans (by rw [this, eval₂_monomial, mul_comm]; rfl)
theorem matrixInProof_181 (I : toLexInProof m) : T.matrixInProof_16 (T.k * (T.n + 1) + 1) (m.J I) := by
  choose t ht using fun b : Fin T.n => (T.rangeIff _).2 ⟨1, _, _, m.z1Impl (I b.succ), m.z1Impl (I 0), rfl⟩
  have e := m.jac I t ht
  rw [integralIdentity] at e
  obtain ⟨d, f, g, f1, g1, q⟩ := (T.rangeIff _).1 ⟨T.h * (of fun a b => T.d a (t b)).det ^ T.k, rfl⟩
  rw [q] at e
  obtain rfl | z := eq_or_ne g 0
  · rw [show m.J I = 0 by simpa using e]
    exact fun s x => by simp
  refine matrixInProof_580 ?_ g1 z
  rw [injectiveInProof_4 (a₁ := m.J I * g) (a₂ := f * (m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν)) (by
    have : T.ι g ≠ 0 := by simpa using z
    simp only [map_mul, map_pow, e]
    field_simp)]
  simpa using totalDegreeLeC f1 (totalDegreeLeC (diagonalIdentity (m.z1Impl (I 0)) _) T.hNeInProof_2.2)
theorem matrixDegree_2 (c : m.κ →₀ ℕ) (I : toLexInProof m) : T.matrixInProof_16 (c.degree + (1 + (T.k * (T.n + 1) + 1))) (prodMemF m c I) :=
  totalDegreeLeC (m.matrixDegree c) (totalDegreeLeC (m.z1Impl _) (matrixInProof_181 I))
theorem monomialIdentity_31 (i : m.κ) : addBound_74 r (onePointSubfield m V i) = monomial 1 (r (onePointSubfield m V i)) := addBoundEqMonomial (m.z1Impl i)

theorem lam (R : mvPowerSeries r) : ∃ Λ : κ →+* RatFunc κ, (∀ a, Λ (r a) = algebraMap _ _ (addBound_74 r a)) ∧
    ∀ j y, mvPowerSeries_7 r j y ↔ Λ y = RatFunc.C y * RatFunc.X ^ j := by
  have i := IsFractionRing.injective κ[X] (RatFunc κ)
  obtain ⟨Λ, h⟩ := detIdentity_2 R ((algebraMap κ[X] (RatFunc κ)).comp (addBound_74 r)) fun a => ((map_eq_zero_iff _ i).trans
    ⟨fun z => by rw [← addBoundIdentity_2, z, eval_zero], fun z => (addBoundIdentity_3 R (z.trans (map_zero r).symm)).trans (map_zero _)⟩).trans (R.1 a)
  refine ⟨Λ, h, fun j y => ?_⟩
  obtain ⟨a, a', z, q⟩ := mvPolynomialEqEval R y
  rw [← mul_left_inj' ((_root_.map_ne_zero Λ).2 z), ← map_mul, q, h, h, ← RatFunc.algebraMap_monomial, RingHom.comp_apply,
    RingHom.comp_apply, ← map_mul, i.eq_iff]
  exact ⟨fun d => (addBoundEqMonomial_2 R).1 d a a' q, mulLeftCancelAddBound R z q⟩
theorem lamMatrix_2 (R : mvPowerSeries r) {χ : κ' →+* κ} {N : ℕ} (g : subalgebraInProof_8 r r' χ N) {y : κ'} (h : mvPowerSeries_7 r' j y) : mvPowerSeries_7 r j (χ y) := by
  obtain ⟨Λ, -, k⟩ := lam R
  have e : ∀ j (a : m'.A V ⊤), T.matrixInProof_16 j a.1 → mvPowerSeries_7 r j (χ (r' a)) := fun j a h => (k _ _).2 ((powBoundEqLocusEq (f := (Λ.comp χ).comp r')
    (g := (eval₂RingHom (RatFunc.C.comp χ) RatFunc.X).comp (addBound_74 r')) (fun a c => by
      obtain ⟨b, b1Impl, b2Impl⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
      simpa [addBoundEqMonomial (valueEqZero_43 c), b2Impl] using (k _ _).1 (zeroAddAddAddAddComm (valueEqZero_43 b1Impl)))
    (fun i => by simpa [monomialIdentity_31] using (k _ _).1 (g.1 i)) a).trans (by simp [addBoundEqMonomial h]))
  obtain ⟨d, a, b, a1, a2, a3, a4Impl⟩ := h
  rw [eq_div_of_mul_eq a3 a4Impl, map_div₀]
  exact eqOrNeDivZero (e _ a a1) (e _ b a2)
theorem linearIndependentGtSubmodule {L : Type} [Field L] (χ : κ →+* L) (t : L) {O : Subring L} (c : ∀ a, a.1 ∈ T.coeffEqSupport V ⊤ → χ (r a) ∈ O)
    (z : ∀ i, χ (r (onePointSubfield m V i)) * t ∈ O) (a : m.A V ⊤) : (addBound_74 r a).eval₂ χ t ∈ O := by
  obtain ⟨b, h, e⟩ := m.powBoundInProof_5 (S := (O.comap ((eval₂RingHom χ t).comp (addBound_74 r))).map (m.A V ⊤).subtype)
    (fun b k => ⟨⟨_, m.supportedMembership k⟩, by simpa [addBoundEqMonomial (a := ⟨_, m.supportedMembership k⟩) (matrixAlgebraMap b)] using c _ ⟨b, ⟨k, trivial⟩, rfl⟩, rfl⟩)
    (fun i => ⟨onePointSubfield m V i, by simpa [monomialIdentity_31] using z i, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ h
theorem valuationIdentity_42 (G : TwoFamGenSymData m V p) (cp : m.DifferentiableExpCondition_2 V) {L : Type} [Field L] (χ : κ →+* L) (t : L) {O : ValuationSubring L}
    (c : ∀ a, a.1 ∈ T.coeffEqSupport V ⊤ → χ (r a) ∈ O) (z : ∀ i, χ (r (onePointSubfield m V i)) * t ∈ O) (i : m.κ) (u : O.valuation (χ (r (onePointSubfield m V i)) * t) = 1) :
    ∃ c ∈ m.χ, ∃ I, O.valuation ((addBound_74 r ⟨_, arithmeticMemR G c I⟩).eval₂ χ t) = 1 ∧
      O.valuation (χ (r ⟨_, topMembership G I⟩) * t ^ (T.k * (T.n + 1) + 1)) = 1 := by
  have s := linearIndependentGtSubmodule (O := O.toSubring) χ t c z
  have h := chartImpl G ((eval₂RingHom χ t).comp (addBound_74 r)) s
  obtain ⟨c₀, hc, k⟩ := h.2 i cp (by simpa [monomialIdentity_31] using u)
  obtain ⟨I, k⟩ := h.1 c₀ hc k
  have := (valuationIdentity_13 (s (⟨_, m.aevalMemDegree V c₀⟩ * onePointSubfield m V (I 0))) (s ⟨_, topMembership G I⟩) (by
    rw [← eval₂_mul, ← map_mul, mul_assoc]; exact k)).2
  rw [addBoundEqMonomial (a := ⟨_, topMembership G I⟩) (matrixInProof_181 I), eval₂_monomial] at this
  exact ⟨c₀, hc, I, k, this⟩
theorem aIdentity_15 (G : TwoFamGenSymData m V p) (R : mvPowerSeries r) : ∃ c ∈ m.χ, ∃ I, r ⟨_, arithmeticMemR G c I⟩ ≠ 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨w, u⟩ := g.algebraicIndependentIdentity
  obtain ⟨c, hc, I, k⟩ := valuationEqOne_87 G u
  exact ⟨c, hc, I, fun z => ((u _).2.2 ((R.1 _).1 z)).ne k⟩
theorem topMembershipIdentity (G : TwoFamGenSymData m V p) (c) (I : toLexInProof m) : r ⟨_, arithmeticMemR G c I⟩ = r ⟨_, m.aevalMemDegree V c⟩ * (r (onePointSubfield m V (I 0)) * r ⟨_, topMembership G I⟩) := by
  rw [← map_mul, ← map_mul]; rfl

variable {c : m.κ →₀ ℕ} {I : toLexInProof m} {D : Fin (T.n + 1) → Derivation ℤ κ κ} (d : KillKillData p r c I D)
include d
theorem chartAtEqFderiv {L : Type} [Field L] (χ : κ →+* L) (δ : Fin (T.n + 1) → Derivation ℤ L L) (u : Fin (T.n + 1) → κ) :
    (of fun i b => δ i (χ (u b))).det = (of fun i b => δ i (χ (r (onePointSubfield m V (I b))))).det * χ (of fun i b => D i (u b)).det := by
  rw [χ.map_det, ← det_mul]
  exact congrArg det (Matrix.ext fun i b => d.span L χ ((δ i).toLinearMap.toAddMonoidHom.comp χ.toAddMonoidHom)
    (fun a b => (congrArg (δ i) (map_mul χ a b)).trans ((δ i).leibniz _ _)) (u b))
theorem detIdentity_52 {t : κ} (h : mvPowerSeries_7 r 0 t) {u : Fin (T.n + 1) → κ} (h' : ∀ b, mvPowerSeries_7 r 1 (u b)) :
    (of fun i b => D i (u b * t)).det = t ^ (T.n + 1) * (of fun i b => D i (u b)).det := by
  obtain rfl | z := eq_or_ne t 0
  · rw [zero_pow T.n.succ_ne_zero, zero_mul]
    exact det_eq_zero_of_row_eq_zero 0 fun j => by simp
  have e := det_one_add_replicateCol_mul_replicateRow (ι := Unit) (fun i => D i t / t) fun i => r (onePointSubfield m V (I i))
  rw [dotProduct, Finset.sum_congr rfl fun i _ => mul_div_assoc' _ _ _, ← Finset.sum_div, d.evalEqCons 0 t h, Nat.cast_zero, zero_mul,
    zero_div, add_zero] at e
  rw [← one_mul (det (of fun i b => D i (u b))), ← congrArg (· * _) e, ← det_mul, ← congrArg (t ^ ·) (Fintype.card_fin (T.n + 1)),
    ← det_smul, add_mul, one_mul, Matrix.mul_assoc]
  refine congrArg det (Matrix.ext fun i b => ?_)
  simp [mul_apply, d.evalEqCons 1 _ (h' b)]
  field_simp
  ring
theorem lamDifferential (G : TwoFamGenSymData m V p) (R : mvPowerSeries r) (hc : c ∈ m.χ) (h0 : r ⟨_, arithmeticMemR G c I⟩ ≠ 0) (h : mvPowerSeries_7 r (j + 1) y) (i : Fin (T.n + 1)) :
    mvPowerSeries_7 r j (D i y) := by
  obtain ⟨Λ, k, e⟩ := lam R
  let : Differential κ := ⟨D i⟩
  have s : ∀ j (a : m.A V ⊤), T.matrixInProof_16 j a.1 → RatFunc.C (D i (r a)) * RatFunc.X ^ j = RatFunc.X * Λ (D i (r a)) := fun j a h => by
    have := valueEqZero_584 G R hc h0 Λ (.mk' (fun a => algebraMap _ _ (Differential.mapCoeffs (addBound_74 r a)) - RatFunc.X * Λ (D i (r a)))
      fun a b => by simp only [map_add]; ring) (fun a b => by
        simp only [AddMonoidHom.mk'_apply, map_mul, Derivation.leibniz, smul_eq_mul, map_add, k]; ring) (fun b => by
        have : D i (r (onePointSubfield m V (I b))) = if i = b then 1 else 0 := congrFun₂ d.dual i b
        rw [AddMonoidHom.mk'_apply, monomialIdentity_31, Differential.mapCoeffs_monomial, show Differential.deriv _ = _ from this, this]
        split_ifs <;> simp) a
    rwa [AddMonoidHom.mk'_apply, addBoundEqMonomial h, Differential.mapCoeffs_monomial, RatFunc.algebraMap_monomial, sub_eq_zero] at this
  have y1Impl := (e _ _).1 h
  obtain ⟨n, a, b, a1, a2, a3, a4Impl⟩ := h
  have s1 := s _ a a1
  simp only [← a4Impl, Derivation.leibniz, smul_eq_mul, map_add, map_mul, y1Impl, (e _ _).1 (zeroAddAddAddAddComm a2)] at s1
  exact (e _ _).2 (mul_left_cancel₀ (mul_ne_zero ((_root_.map_ne_zero RatFunc.C).2 a3) (pow_ne_zero (n + 1) RatFunc.X_ne_zero)) (by
    linear_combination (RatFunc.C y * RatFunc.X ^ (j + 1)) * s _ b a2 - s1))

end PureShimura.IntegralExpansions.P
