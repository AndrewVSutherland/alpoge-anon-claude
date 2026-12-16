import P.FunctionFieldValuations.IntegralClosures.EqnToSubringSubringAevalAevalData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.BivariateAevalAevalTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module BivariateRatTheory
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L] {R : Subring K}
  {f z : L} {G : K[X][Y]} (E : rowInProof f z R G)
include E

theorem pNeNatDegree : aevalAeval f z G = 0 := (E.ker G).2 dvd_rfl

theorem adjoinRootMaximalIdeal {p : K[X][Y]} (hp : p ∈ subringInProof_36 R) (h : aevalAeval f z p = 0) : ∃ q ∈ subringInProof_36 R, p = G * q := by
  obtain ⟨q, rfl⟩ := (E.ker p).1 h
  exact ⟨q, lamMembership_3 E.mem E.monic hp, rfl⟩

theorem aevalAevalNeZero_2 (hf : Transcendental K f) : aevalAeval f z (derivative G) ≠ 0 := fun e => by
  have := finiteDimensionalInProof hf
  have n : G.natDegree ≠ 0 := E.degree ▸ finrank_pos.ne'
  exact n (derivative_eq_zero.1
    (eq_zero_of_dvd_of_natDegree_lt ((E.ker _).1 e) (natDegree_derivative_lt n)))

theorem monicDegree : rowInProof f z ⊤ G := ⟨subringIffCoeff.2 fun _ _ => trivial, E.monic, E.degree, E.ker, E.top⟩

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (hA : ∀ y ∈ gen R {f, z}, v y ≤ 1)
  {s w r : L} {a c : K}
include hA

omit E in
theorem small {x : L} (h : v x < 1) {p : K[X][Y]} (hp : p ∈ subringInProof_36 R) : v (x * aevalAeval f z p) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le h (hA _ (aevalAevalMemGen hp))

theorem aevalAevalEqOne_2 (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R) (u : v s = 1)
    (h1 : v (f - algebraMap K L a) < 1) (h2 : v (z - algebraMap K L c) < 1)
    (e : s * (f - algebraMap K L a) = (z - algebraMap K L c) * w) : v (aevalAeval f z (diagonalEqSubmoduleZMod G)) = 1 := by
  replace hs := valuationIdentity_17 hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := valuationIdentity_17 hw
  obtain ⟨w, hw, rfl⟩ := hw
  obtain ⟨q, hq, k⟩ := adjoinRootMaximalIdeal E (sub_mem (mul_mem hs (sub_mem idealMembership_3 (subringMembership_56 ha)))
    (mul_mem (sub_mem subringMembership_53 (subringMembership_56 hc)) hw))
    (by simpa only [map_sub, map_mul, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (diagonalEqSubmoduleZMod p)) k
  simp only [subIdentity_92, mulEqAdd_25, derivativeIdentity, valueEqZero_611, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, map_one, map_zero, pNeNatDegree E] at k
  refine (hA _ (aevalAevalMemGen (coeffMemR E.mem))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_add_lt (v.map_sub_lt (small v hA l hq) (small v hA h1 (coeffMemR hs))) (small v hA h2 (coeffMemR hw)) using 2
  linear_combination k

theorem aevalAevalEqOne_4 (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R) (u : v s = 1)
    (h1 : v (f - algebraMap K L a) < 1) (h2 : v (z - algebraMap K L c) < 1)
    (e : s * (z - algebraMap K L c) = (f - algebraMap K L a) * w) : v (aevalAeval f z (derivative G)) = 1 := by
  replace hs := valuationIdentity_17 hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := valuationIdentity_17 hw
  obtain ⟨w, hw, rfl⟩ := hw
  obtain ⟨q, hq, k⟩ := adjoinRootMaximalIdeal E (sub_mem (mul_mem hs (sub_mem subringMembership_53 (subringMembership_56 hc)))
    (mul_mem (sub_mem idealMembership_3 (subringMembership_56 ha)) hw))
    (by simpa only [map_sub, map_mul, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (derivative p)) k
  simp only [derivative_mul, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, map_one, map_zero, pNeNatDegree E] at k
  refine (hA _ (aevalAevalMemGen (derivativeMemR E.mem))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_add_lt (v.map_sub_lt (small v hA l hq) (small v hA h2 (derivativeMemR hs))) (small v hA h1 (derivativeMemR hw)) using 2
  linear_combination k

theorem aevalAevalEqOne_3 (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (hr : r ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R)
    (u : v (2 * s) = 1) (h1 : v (f - algebraMap K L a) < 1) (h2 : v z < 1) (h3 : v (algebraMap K L c) < 1)
    (e : s * z * z = (f - algebraMap K L a) * w + algebraMap K L c * r) (h4 : v (aevalAeval f z (derivative G)) < 1) :
    v (aevalAeval f z (derivative (derivative G))) = 1 := by
  replace hs := valuationIdentity_17 hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := valuationIdentity_17 hw
  obtain ⟨w, hw, rfl⟩ := hw
  replace hr := valuationIdentity_17 hr
  obtain ⟨r, hr, rfl⟩ := hr
  obtain ⟨q, hq, k⟩ := adjoinRootMaximalIdeal E (sub_mem (mul_mem (mul_mem hs subringMembership_53) subringMembership_53)
    (add_mem (mul_mem (sub_mem idealMembership_3 (subringMembership_56 ha)) hw) (mul_mem (subringMembership_56 hc) hr)))
    (by simpa only [map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (derivative (derivative p))) k
  simp only [derivative_mul, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, derivative_one, map_one, map_zero, pNeNatDegree E] at k
  refine (hA _ (aevalAevalMemGen (derivativeMemR (derivativeMemR E.mem)))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_sub_lt (v.map_add_lt (v.map_add_lt (small v hA l hq) (small v hA h4 (add_mem (derivativeMemR hq) (derivativeMemR hq))))
    (v.map_add_lt (small v hA h1 (derivativeMemR (derivativeMemR hw))) (small v hA h3 (derivativeMemR (derivativeMemR hr)))))
    (small v hA h2 (add_mem (mul_mem (derivativeMemR (derivativeMemR hs)) subringMembership_53) (nsmul_mem (derivativeMemR hs) 4))) using 2
  simp only [map_add, map_mul, map_natCast, aevalAeval_Y, nsmul_eq_mul]
  push_cast
  linear_combination k

end

theorem specIdentity (hf : Transcendental K f) (d : Derivation K L L) (P : valuationSubringInProof K L) (h1 : P.1 f ≤ 1) (h2 : P.1 z ≤ 1)
    (h : ∀ x, P.1 x ≤ 1 → ∃ s ∈ gen (⊤ : Subring K) {f, z}, P.1 s = 1 ∧ s * x ∈ gen (⊤ : Subring K) {f, z}) :
    P.1 (d f / aevalAeval f z (derivative G)) = P.1 (d P.u) := by
  replace E := monicDegree E
  have hA : ∀ y ∈ gen (⊤ : Subring K) {f, z}, P.1 y ≤ 1 := (genBound (C := P.1.valuationSubring.toSubring)).2
    ⟨fun a _ => algebraMapLeOne P a, by rintro _ (rfl | rfl); exacts [h1, h2]⟩
  have n := aevalAevalNeZero_2 E hf
  have k := differentialEqAevalAeval (f := f) (z := z) d G
  rw [pNeNatDegree E, map_zero] at k
  set θ := d f / aevalAeval f z (derivative G)
  have e1 : d f = aevalAeval f z (derivative G) * θ := (mul_div_cancel₀ _ n).symm
  have e2 : d z = -(aevalAeval f z (diagonalEqSubmoduleZMod G) * θ) := mul_left_cancel₀ n (by rw [e1] at k; linear_combination -k)
  have le (y) (hy : y ∈ gen (⊤ : Subring K) {f, z}) : P.1 (d y) ≤ P.1 θ := by
    obtain ⟨p, hp, rfl⟩ := valuationIdentity_17 hy
    have : d (aevalAeval f z p) = aevalAeval f z (diagonalEqSubmoduleZMod p * derivative G - derivative p * diagonalEqSubmoduleZMod G) * θ := by
      rw [differentialEqAevalAeval, e1, e2, map_sub, map_mul, map_mul]; ring
    rw [this, map_mul]
    exact mul_le_of_le_one_left' (hA _ (aevalAevalMemGen (subringIffCoeff.2 fun _ _ => trivial)))
  refine le_antisymm ?_ ?_
  · have t1 := P.specMapIdentity h1
    have t2 := P.specMapIdentity h2
    have t0 : f - algebraMap K L (P.ev f) ≠ 0 := fun e => transcendentalIffRange.1 hf ⟨_, (sub_eq_zero.1 e).symm⟩
    rcases le_total (P.1 (z - algebraMap K L (P.ev z))) (P.1 (f - algebraMap K L (P.ev f))) with l | l
    · obtain ⟨s, s1, s2, s3Impl⟩ := h (_ / _) ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ l zero_le))
      have := evalLeAevalIdentity d P h1
      rwa [e1, map_mul, aevalAevalEqOne_4 E P.1 hA s1 s3Impl trivial trivial s2 t1 t2 (by field_simp), one_mul] at this
    · have t0 : z - algebraMap K L (P.ev z) ≠ 0 := fun e => t0 (by simpa [e] using l)
      obtain ⟨s, s1, s2, s3Impl⟩ := h (_ / _) ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ l zero_le))
      have := evalLeAevalIdentity d P h2
      rwa [e2, Valuation.map_neg, map_mul, aevalAevalEqOne_2 E P.1 hA s1 s3Impl trivial trivial s2 t1 t2 (by field_simp),
        one_mul] at this
  · obtain ⟨s, s1, s2, s3Impl⟩ := h P.u (oneStrictBound_9 P).le
    have : s * d P.u = d (s * P.u) - P.u * d s := by simp
    rw [show P.1 (d P.u) = P.1 (s * d P.u) by rw [map_mul, s2, one_mul], this]
    refine P.1.map_sub_le (le _ s3Impl) ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' (oneStrictBound_9 P).le).trans (le _ s1)

omit E in
theorem valuationIdentityIffExp {d : Derivation K L L} (hd : d ≠ 0) (P : valuationSubringInProof K L) {y : L} (h : P.1 y < 1) :
    P.valuationIdentity y = 1 ↔ P.1 (d y) = P.1 (d P.u) := by
  refine ⟨fun e => (isSeparableMapDivNe hd P e).2, fun e => ?_⟩
  have l := oneBound_151 P h
  have n : 0 < P.1 (d P.u) := by simpa [zero_lt_iff] using (isSeparableMapDivNe hd P P.withZeroIdentity.2.1).1
  obtain ⟨w, rfl⟩ : ∃ w, y = P.u * w := ⟨_, (mul_div_cancel₀ _ (valueNeZero_83 P)).symm⟩
  rw [mul_div_cancel_left₀ _ (valueNeZero_83 P)] at l
  rcases l.eq_or_lt with l' | l'
  · rw [valuationSubringInProof.valuationIdentity, map_mul, l', mul_one]; exact P.withZeroIdentity.2.1
  · refine (e.not_lt ?_).elim
    rw [d.leibniz, smul_eq_mul, smul_eq_mul]
    refine P.1.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_mul_right (evalLeAevalIdentity d P l) _).trans_lt (mul_lt_of_lt_one_left n (oneStrictBound_9 P))
    · exact mul_lt_of_lt_one_left n l'

end Arithmetic.FunctionFieldValuations.BivariateAevalAevalTheory
