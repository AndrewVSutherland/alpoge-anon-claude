import P.PadicFrobeniusMethod.WeightSupportedMatrices.ScalarColumnImage
import P.PadicFrobeniusMethod.WeightSupportedMatrices.StdNegDotProduct
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.Decompositions
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R] {Λ : LtImpl l} {A : Subring R} {Ψ toAffinePoint_50 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : FlipCondition n R}

variable {w w' : diagonalFMembershipDiagonal l}
variable (H Λ) in
def AckMembershipReflCondition (w : diagonalFMembershipDiagonal l) : Prop := ∃ ω ∈ tailIdentity_2 H Λ, ∀ v, w v = ω v
theorem AckMembershipReflCondition.ackMembership : AckMembershipReflCondition H Λ (.refl _) := ⟨1, one_mem _, fun _ => rfl⟩
theorem AckMembershipReflCondition.mul (h : AckMembershipReflCondition H Λ w) (h' : AckMembershipReflCondition H Λ w') : AckMembershipReflCondition H Λ (w'.trans w) :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, mul_mem a c, fun v => by rw [AddEquiv.trans_apply, b, d]; rfl⟩
theorem AckMembershipReflCondition.fderivIdentity (h : AckMembershipReflCondition H Λ w) : AckMembershipReflCondition H Λ w.symm :=
  let ⟨_, a, b⟩ := h; let ⟨ω, c, d, _⟩ := tailIdentityLeSubmonoid a
  ⟨ω, c, fun v => w.symm_apply_eq.2 (by rw [b]; exact (LinearMap.congr_fun d v).symm)⟩
variable (H Λ A) in
def rangeFilter : Set (FlipCondition n R) := {g | g ∈ G H Λ A ∧ ∃ w, ProjectiveVarietiesCondition H w g ∧ AckMembershipReflCondition H Λ w}
theorem rangeFilter.mul (h : g ∈ rangeFilter H Λ A) (h' : g' ∈ rangeFilter H Λ A) : g * g' ∈ rangeFilter H Λ A :=
  let ⟨a, _, b, b'⟩ := h; let ⟨c, _, d, d'⟩ := h'; ⟨mul_mem a c, _, b.mul d, b'.mul d'⟩
theorem rangeFilter.tor (h : g ∈ T H A) : g ∈ rangeFilter H Λ A := ⟨gMembership h, _, reflInProof h, .ackMembership⟩
theorem rangeFilter.fderivIdentity (γ : TwoFamGenSymData H R) (h : g ∈ rangeFilter H Λ A) : ∃ g' ∈ rangeFilter H Λ A, g * g' = 1 :=
  let ⟨a, _, b, b'⟩ := h; let ⟨g', c, d⟩ := mulEqOne γ a; ⟨g', ⟨c, _, b.fderivIdentity d, b'.fderivIdentity⟩, d⟩
theorem rangeFilter.N [Nontrivial R] (γ : TwoFamGenSymData H R) (h : g ∈ rangeFilter H Λ A) : g ∈ N H Λ A :=
  let ⟨a, _, b, _⟩ := h; ⟨a, fun j hj => let ⟨i, e, _⟩ := b.ex γ a j; ⟨i, b.scalarColumnImage hj e⟩⟩
theorem mulMemOfReal (γ : TwoFamGenSymData H R) (hm : IsUnit (m : R)) : ∃ p : R, 2 * p = m ∧ IsUnit p :=
  ⟨Ring.inverse 2 * m, by rw [← mul_assoc, Ring.mul_inverse_cancel _ γ.two, one_mul], γ.two.ringInverse.mul hm⟩
theorem StdIsUnitSepKaData.mulIdentity_669 (γ : StdIsUnitSepKaData H R) (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) : ∃ p : R, IsUnit p ∧ ∀ a ∈ A, ∀ b ∈ A,
    p * b * a = -1 → ∃ s ∈ rangeFilter H Λ A, x H i a = x H j (-b) * s * x H j (-b) := by
  have hj := valueNeZero_30 e hi
  obtain ⟨m, ν, c, hm⟩ := γ.arithmeticActionIdentity_3 j i hj ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := mulMemOfReal γ.toTwoFamGenSymData hm
  refine ⟨p, up, fun a ha b hb f => ⟨_, ⟨mul_mem (mul_mem (leSupRightMvPolynomialMem hj (topMemRangeBound_2 e h) hb) (leSupRightMvPolynomialMem hi h ha)) (leSupRightMvPolynomialMem hj (topMemRangeBound_2 e h) hb), _,
    twoInProof_4 γ.toTwoFamGenSymData c hp f, _, tailIdentityMembership c (topMemRangeBound_2 e h), fun _ => rfl⟩, ?_⟩⟩
  rw [mul_assoc, mul_assoc, mulEqOne_27 γ.toTwoFamGenSymData hj, mul_one, ← mul_assoc, mul_eq_one_comm.1 (mulEqOne_27 γ.toTwoFamGenSymData hj b), one_mul]
theorem ProjectiveVarietiesCondition.pass [Nontrivial R] (γ : TwoFamGenSymData H R) (hg : g ∈ G H Λ A) (h : ProjectiveVarietiesCondition H w g) (hi : H.wt i ≠ 0) (k : H.wt i ∈ Λ) :
    ∃ i' c, H.wt i' = w.symm (H.wt i) ∧ H.wt i' ≠ 0 ∧ H.wt i' ∈ Λ ∧ ∀ a, x H i a * g = g * x H i' (c * a) := by
  obtain ⟨g', g1, e⟩ := mulEqOne γ hg
  obtain ⟨i', e1, e2⟩ := (h.fderivIdentity e).ex γ g1 i
  refine ⟨i', g' i' i, e1, e1 ▸ (map_ne_zero_iff _ w.symm.injective).2 hi, by simpa using add_mem e2 k, fun a => ?_⟩
  rw [← one_mul (x H i a), ← e, mul_assoc g, (h.fderivIdentity e).conj (logBoundDiagonal γ g1) hi e1, mul_assoc, mul_assoc, mul_eq_one_comm.1 e, mul_one]
theorem diagonalFMembershipIdentity_3 (γ : TwoFamGenSymData H R) (h : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν) (v) : diagonalFMembership H R v * g * diagonalFMembership H R v = diagonalFMembership H R v := Matrix.ext fun a b => by
  rw [diagonalFMembership, mul_diagonal, diagonal_mul, diagonal_apply]
  by_cases f : H.wt a = H.wt b
  · rw [sub_eq_zero.1 (show g a b - (1 : FlipCondition n R) a b = 0 from ((mvPolynomialIffSubmodule γ).1 h).2 a b fun z => vNeZero z (sub_eq_zero.2 f)), one_apply, ← f]
    split_ifs <;> simp
  · rw [if_neg fun z : a = b => f (by rw [z])]
    split_ifs with p q
    exacts [(f (p.trans q.symm)).elim, mul_zero _, by simp, by simp]
theorem diagonalFMembershipIdentity (v) : diagonalFMembership H R v * diagonalFMembership H R v = diagonalFMembership H R v := by
  rw [diagonalFMembership, diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp
theorem submoduleEqM {P Q u u' : FlipCondition n R} (h1 : g * Q = P * g * Q) (h2 : P * g' = g' * Q) (h3 : P * u * P = P) (h4 : Q * u' * Q = Q)
    (e : u * g = g' * u') : g * Q = g' * Q :=
  calc g * Q = P * u * P * g * Q := by rw [h3, ← h1]
    _ = P * u * (P * g * Q) := by simp only [mul_assoc]
    _ = P * (u * g) * Q := by rw [← h1]; simp only [mul_assoc]
    _ = g' * (Q * u' * Q) := by rw [e, ← mul_assoc, h2]; simp only [mul_assoc]
    _ = g' * Q := by rw [h4]
theorem StdIsUnitSepKaData.aevalEqU (γ : StdIsUnitSepKaData H R) (h : MvPolynomialIsHomogeneousCondition H.L g) (e : g * diagonalFMembership H R 0 = diagonalFMembership H R 0) : g ∈ submoduleInProof_7 H R {0} := fun a b f => by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (show H.wt a - H.wt b ≠ 0 from f)
  obtain ⟨z, hz⟩ := γ.toTwoFamGenSymData.valuationBound_6 (singleIdentity_22 (Pi.single k 1))
  have z0 : diagonalFMembership H R 0 *ᵥ z = z := funext fun s => by
    rw [diagonalFMembership, mulVec_diagonal]
    split_ifs with p
    exacts [one_mul _, by rw [γ.toTwoFamGenSymData.valueEqZero_7 (S := {0}) (y := z) (hz ▸ submoduleMembership_24 _) p, mul_zero]]
  have z1Impl : g *ᵥ z = z := by rw [← z0, mulVec_mulVec, e]
  have := h z
  rw [z1Impl, ← hz] at this
  have := existsNeZeroInjective this a b
  rw [ringHomEqSupport, mul_diagonal, diagonal_mul, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
  exact (γ.sep a b k hk).mul_right_eq_zero.1 (by push_cast; linear_combination -this)
theorem ProjectiveVarietiesCondition.aevalIff_3 (h : ProjectiveVarietiesCondition H w g) (v) : g * diagonalFMembership H R v = diagonalFMembership H R (w v) * g * diagonalFMembership H R v := by rw [h.inlGtInr, mul_assoc, diagonalFMembershipIdentity]
theorem StdIsUnitSepKaData.statement_eq_proof_type (γ : StdIsUnitSepKaData H R) (hm : MvPolynomialIsHomogeneousCondition H.L g) (h0 : g * diagonalFMembership H R 0 = diagonalFMembership H R 0 * g * diagonalFMembership H R 0) (hg : g' ∈ G H Λ A) (h : ProjectiveVarietiesCondition H w g')
    {u u'} (hu : u ∈ mvPolynomialInProof_6 H Λ ⊤ μ) (hu' : u' ∈ mvPolynomialInProof_6 H Λ ⊤ ν) (e : u * g = g' * u') : g = g' := by
  obtain ⟨s, s1, s2⟩ := mulEqOne γ.toTwoFamGenSymData hg
  have h1 := submoduleEqM h0 (by simpa only [map_zero] using h.inlGtInr 0) (diagonalFMembershipIdentity_3 γ.toTwoFamGenSymData hu 0) (diagonalFMembershipIdentity_3 γ.toTwoFamGenSymData hu' 0) e
  have h2 := h.mul (reflInProof_5 (γ.aevalEqU ((logBoundDiagonal γ.toTwoFamGenSymData s1).mul hm) (by rw [mul_assoc, h1, ← mul_assoc, mul_eq_one_comm.1 s2, one_mul])))
  rw [← mul_assoc, s2, one_mul] at h2
  ext a b
  simpa [diagonalFMembership] using existsNeZeroInjective (submoduleEqM (h2.aevalIff_3 (H.wt b)) (h.inlGtInr _) (diagonalFMembershipIdentity_3 γ.toTwoFamGenSymData hu _) (diagonalFMembershipIdentity_3 γ.toTwoFamGenSymData hu' _) e) a b
theorem diagonalFMembershipIdentity_2 : PureShimura.isKillingDistinct H.L R * diagonalFMembership H R 0 = diagonalFMembership H R 0 * PureShimura.isKillingDistinct H.L R := Matrix.ext fun a b => by
  rw [diagonalFMembership, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a + H.wt b = 0
  · simp [eq_neg_of_add_eq_zero_right f]
  · have : (H.L.c a * H.L.c b).trace = 0 := Finset.sum_eq_zero fun s _ => (Matrix.mul_apply (M := H.L.c a) (N := H.L.c b)).trans <|
      Finset.sum_eq_zero fun t _ => by_contra fun z => f (by
      have h1 := H.grImpl _ _ _ (left_ne_zero_of_mul z)
      rw [H.grImpl _ _ _ (right_ne_zero_of_mul z), ← add_assoc] at h1
      simpa using h1)
    simp [PureShimura.isKillingDistinct, this]
theorem singleEqDiagonal_5 (hi : H.wt i = 0) : ad H.L R (Pi.single i 1) = diagonal fun a => (H.L.c i a a : R) := by
  rw [derivativeEqCoeff]; ext a b
  by_cases f : a = b
  · simp [f]
  · simp [f, show H.L.c i a b = 0 from by_contra fun z => f (aIdentity_34 hi z).1]
theorem diagonalFMembershipIdentity_4 [IsDomain R] (γ : TwoFamGenSymData H R) (h : g ∈ N H Λ A) (e : g * g' = 1) : g' * diagonalFMembership H R 0 = diagonalFMembership H R 0 * g' * diagonalFMembership H R 0 := by
  have hm := logBoundDiagonal γ h.1
  have h0 : ∀ a j, H.wt a = 0 → H.wt j ≠ 0 → g a j = 0 := fun a j f hj => by_contra fun z => by
    obtain ⟨i, hi⟩ := h.2 j hj
    obtain rfl : a = i := by_contra fun y => z (hi a y)
    have c1 := hm.singleIdentity_3 e (Pi.single j 1)
    have c2 : ∀ M, g' * (g * M) = M := fun M => by rw [← mul_assoc, mul_eq_one_comm.1 e, one_mul]
    have c3Impl : (g * ad H.L R (Pi.single j 1) * g') ^ 3 = g * ad H.L R (Pi.single j 1) ^ 3 * g' := by simp only [pow_succ, pow_zero, one_mul, mul_assoc, c2]
    rw [← c1, γ.expIdentity j hj, mul_zero, zero_mul, scalarColumnImage hi, matrixMapSmulEq, singleEqDiagonal_5 f, smul_pow, diagonal_pow] at c3Impl
    have ofNatCond := γ.inj (y := Pi.single a 1) (by
      rw [singleEqDiagonal_5 f, ← diagonal_zero]; congr 1; funext s
      simpa [z] using existsNeZeroInjective c3Impl s s)
    simpa using congrFun ofNatCond a
  have h1 : gᵀ * diagonalFMembership H R 0 = diagonalFMembership H R 0 * gᵀ * diagonalFMembership H R 0 := Matrix.ext fun a b => by
    rw [diagonalFMembership, mul_diagonal, mul_diagonal, diagonal_mul, transpose_apply]
    by_cases p : H.wt a = 0 <;> by_cases q : H.wt b = 0 <;> simp [p, q, h0]
  have h2 : PureShimura.isKillingDistinct H.L R * g' = gᵀ * PureShimura.isKillingDistinct H.L R := by
    conv_lhs => rw [← hm.isKillingDistinct e]
    rw [mul_assoc, e, mul_one]
  refine ((isUnit_iff_isUnit_det _).2 γ.isKillingDistinct).mul_left_cancel ?_
  rw [← mul_assoc, h2, mul_assoc, diagonalFMembershipIdentity_2, ← mul_assoc, h1, ← mul_assoc, ← mul_assoc, diagonalFMembershipIdentity_2, mul_assoc _ _ g', h2]
  simp only [mul_assoc, diagonalFMembershipIdentity_2]

theorem StdIsUnitSepKaData.rangeFilterEqMul_3 [Nontrivial R] (γ : StdIsUnitSepKaData H R) (hμ : subringPadicAlgCl H Λ μ) (hν : subringPadicAlgCl H Λ ν) {J : Set (FlipCondition n R)} (h1 : 1 ∈ J)
    (hJImpl : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν ∨ ¬IsUnit a → ∀ y ∈ J, x H i a * y ∈ J) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ μ, ∃ s ∈ rangeFilter H Λ ⊤, ∃ y ∈ J, g = u * s * y := by
  have := valuationIdentity_6 γ.toTwoFamGenSymData γ.hasFDerivAtIdentity (Z := {z | ∃ s ∈ rangeFilter H Λ ⊤, ∃ y ∈ J, z = s * y}) ?_ hμ ⟨1, rangeFilter.tor (one_mem _), 1, h1, (one_mul _).symm⟩
    (by rintro t _ ⟨s, a, u, b, rfl⟩; exact ⟨_, rangeFilter.mul (rangeFilter.tor (logBoundMemSubring t)) a, u, b, (mul_assoc _ _ _).symm⟩) hg
  · obtain ⟨u, a, _, ⟨s, b, u', c, rfl⟩, e⟩ := this
    exact ⟨u, a, s, b, u', c, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi k1Impl e a _ ⟨s, ⟨s1, w, s2⟩, u, hu, rfl⟩
  obtain ⟨i', c, e1, p1, p2, p3Impl⟩ := s2.1.pass γ.toTwoFamGenSymData s1 hi k1Impl
  obtain ⟨j', d, e2, q1Impl, q2Impl, q3Impl⟩ := s2.1.pass γ.toTwoFamGenSymData s1 (valueNeZero_30 e hi) (topMemRangeBound_2 e k1Impl)
  have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
  by_cases f : 0 < H.wt i' ⬝ᵥ ν ∨ ¬IsUnit (c * a)
  · exact ⟨0, _, ⟨s, ⟨s1, w, s2⟩, _, hJImpl _ _ p1 p2 f u hu, rfl⟩, by rw [oneIdentity_9, one_mul, ← mul_assoc, p3Impl, mul_assoc]⟩
  obtain ⟨f1, f2⟩ := not_or.1 f
  obtain ⟨p, up, r⟩ := γ.mulIdentity_669 (A := ⊤) hi k1Impl e
  obtain ⟨b, hb⟩ := (up.mul (isUnit_of_mul_isUnit_right (not_not.1 f2))).exists_right_inv
  obtain ⟨s', r1, r2⟩ := r a trivial (-b) trivial (by linear_combination -hb)
  refine ⟨- -b, _, ⟨_, rangeFilter.mul r1 ⟨s1, w, s2⟩, _, hJImpl j' (d * - -b) q1Impl q2Impl (Or.inl (by have := hν i' p1 p2; rw [eqNegOfAddEqZeroRightNegDotProductEq e']; omega))
    u hu, rfl⟩, ?_⟩
  rw [r2, mul_assoc, ← mul_assoc (x H j _) s, q3Impl]
  simp only [mul_assoc]
section
variable {k : Type} [Field k] (γ : StdIsUnitSepKaData H k) {g : FlipCondition n k}
include γ
theorem StdIsUnitSepKaData.rangeFilterEqMul (hμ : subringPadicAlgCl H Λ μ) (hν : subringPadicAlgCl H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ μ, ∃ s ∈ rangeFilter H Λ ⊤, ∃ u' ∈ mvPolynomialInProof_6 H Λ ⊤ ν, g = u * s * u' :=
  γ.rangeFilterEqMul_3 hμ hν (J := {y | y ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring k) ν}) (one_mem (mvPolynomialInProof_6 H Λ ⊤ ν)) (fun i a _ b c y hy => c.elim
    (fun c => mul_mem (mvPolynomialMembership_7 (A := ⊤) b c trivial) hy) fun c => by
    rwa [not_not.1 (mt isUnit_iff_ne_zero.2 c), oneIdentity_9, one_mul]) hg
theorem StdIsUnitSepKaData.gMemRangeFilter (h : g ∈ N H Λ ⊤) : g ∈ rangeFilter H Λ ⊤ := by
  obtain ⟨g', a, e⟩ := mulEqOne γ.toTwoFamGenSymData h.1
  obtain ⟨u, b, s, ⟨c, w, d, d'⟩, u', f, rfl⟩ := γ.rangeFilterEqMul (baseElim γ.hasFDerivAtIdentity) (baseElim γ.hasFDerivAtIdentity) a
  obtain ⟨v, v1, v2⟩ := invInv γ.toTwoFamGenSymData b
  rw [γ.statement_eq_proof_type (logBoundDiagonal γ.toTwoFamGenSymData a) (diagonalFMembershipIdentity_4 γ.toTwoFamGenSymData h e) c d v1 f (by rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 v2, one_mul])] at e
  exact ⟨h.1, _, d.fderivIdentity (mul_eq_one_comm.1 e), d'.fderivIdentity⟩
end
theorem StdIsUnitSepKaData.adjoinRootMaximalIdeal (γ : StdIsUnitSepKaData H R) (h2 : IsUnit (2 : A)) (a : g ∈ G H Λ A) (b : g' ∈ G H Λ A) (h : ProjectiveVarietiesCondition H w g) (h' : ProjectiveVarietiesCondition H w g') :
    ∃ t ∈ T H A, g = g' * t := by
  obtain ⟨r, r1, r2⟩ := mulEqOne γ.toTwoFamGenSymData b
  obtain ⟨s, -, s2⟩ := mulEqOne γ.toTwoFamGenSymData (mul_mem r1 a)
  exact ⟨r * g, γ.tor (logBoundDiagonal γ.toTwoFamGenSymData (mul_mem r1 a)) s2 (h.mvPolynomialPolynomial_2 (h'.fderivIdentity r2)) fun i => aMembership_3 h2 (mul_mem r1 a) i i,
    by rw [← mul_assoc, r2, one_mul]⟩
theorem StdIsUnitSepKaData.submoduleZModEqAlg [Nontrivial R] (γ : StdIsUnitSepKaData H R) (h2 : IsUnit (2 : A)) : ∃ r : (Fin n → Fin n) → FlipCondition n R, (∀ f, r f ∈ rangeFilter H Λ A) ∧
    ∀ g ∈ rangeFilter H Λ A, ∃ f, ∃ t ∈ T H A, g = r f * t := by
  let Q : (Fin n → Fin n) → FlipCondition n R → Prop := fun f g => g ∈ G H Λ A ∧ ∃ w, (ProjectiveVarietiesCondition H w g ∧ AckMembershipReflCondition H Λ w) ∧ ∀ j, H.wt (f j) = w (H.wt j)
  have : ∀ f, ∃ r ∈ rangeFilter H Λ A, (∃ g, Q f g) → Q f r := fun f => by
    by_cases h : ∃ g, Q f g
    · obtain ⟨g, a, w, b, c⟩ := h
      exact ⟨g, ⟨a, w, b⟩, fun _ => ⟨a, w, b, c⟩⟩
    · exact ⟨1, rangeFilter.tor (one_mem _), fun z => (h z).elim⟩
  choose r r1 r2 using this
  refine ⟨r, r1, fun g ⟨a, w, b⟩ => ?_⟩
  choose f hf using b.1.ex γ.toTwoFamGenSymData a
  obtain ⟨q1Impl, finsuppStrictBound, q2Impl, q3Impl⟩ := r2 f ⟨g, a, w, b, fun j => (hf j).1⟩
  exact ⟨f, γ.adjoinRootMaximalIdeal h2 a q1Impl (fun s t z => b.1 s t (by rwa [← (hf t).1, q3Impl])) q2Impl.1⟩

theorem unitRangeFilter : ForAllDataSubringCondition := fun n l H σ => by
  classical
  obtain ⟨c, hc⟩ := existsIsUnitFactorial_3 σ
  refine ⟨c + n ^ n + 1, by omega, fun Λ k _ ok => ?_⟩
  have γ := hc _ (by omega) k ok.unit'
  refine ⟨fun g hg => ?_, fun w a w' b u p u' q e => ?_, ?_⟩
  · obtain ⟨u, a, s, b, r⟩ := γ.rangeFilterEqMul (baseElim σ) (baseElim σ) hg
    exact ⟨u, a, s, rangeFilter.N γ.toTwoFamGenSymData b, r⟩
  · obtain ⟨a1, _, a2, -⟩ := γ.gMemRangeFilter a
    obtain ⟨b1Impl, _, b2Impl, -⟩ := γ.gMemRangeFilter b
    exact γ.statement_eq_proof_type (logBoundDiagonal γ.toTwoFamGenSymData a1) (by simpa only [map_zero] using a2.aevalIff_3 0) b1Impl b2Impl p q e
  · obtain ⟨r, r1, r2⟩ := γ.submoduleZModEqAlg (Λ := Λ) (hc _ (by omega) _ ok.mvPolynomialIdentity).two
    refine ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; omega),
      fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hg
      exact rangeFilter.N γ.toTwoFamGenSymData (r1 f)
    · obtain ⟨f, t⟩ := r2 g (γ.gMemRangeFilter hg)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ f), t⟩

end PureShimura.ChevalleyGroups.Decompositions
