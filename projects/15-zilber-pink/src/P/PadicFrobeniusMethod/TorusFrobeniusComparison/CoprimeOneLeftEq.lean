import P.PadicFrobeniusMethod.TorusFrobeniusComparison.Module
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.B
open Matrix Dt K
open SubgroupZModCondition (subringInProof isAlgebraicIff)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open SiegelModularVarieties (IdealIndRenameBindData)
variable {D : Dt} {p d M N m : ℕ} {a b k t t' κ γ η : FlipCondition D.n (expAevalIdentity p)} {q : primesSubringMonomial p}

theorem aevalStrictBound (h : m ≠ 0) : ∀ x : expAevalIdentity p, (∀ q, ‖x q‖ ≤ 1) → ∃ z : ℤ, ∀ q : primesSubringMonomial p, ‖(z : ℚ_[q.1.1]) - x q‖ ≤ ‖(m : ℚ_[q.1.1])‖ := by
  have i : ∀ (z : ℤ) (x : expAevalIdentity p) (q : primesSubringMonomial p), ‖x q‖ ≤ 1 → ‖(z : ℚ_[q.1.1]) - x q‖ ≤ 1 := fun z x q h => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_intCast_le_one _ _) ((norm_neg _).trans_le h))
  induction m using induction_on_primes with
  | zero => exact (h rfl).elim
  | one => exact fun x h => ⟨0, fun q => (i 0 x q (h q)).trans_eq (by rw [Nat.cast_one, norm_one])⟩
  | prime_mul l m hl ih =>
    intro x hx
    have o := fun q : primesSubringMonomial p => valuePos_20 q (Nat.pos_of_ne_zero (right_ne_zero_of_mul h))
    obtain ⟨z, hz⟩ := ih (right_ne_zero_of_mul h) x hx
    obtain ⟨y, hy, y1Impl⟩ : ∃ y : expAevalIdentity p, (∀ q, x q = z + m * y q) ∧ ∀ q, ‖y q‖ ≤ 1 := ⟨fun q => (x q - z) / m, fun q => by
      rw [mul_div_cancel₀ _ (norm_pos_iff.1 (o q)), add_sub_cancel], fun q => by
      rw [norm_div, div_le_one (o q), norm_sub_rev]; exact hz q⟩
    obtain ⟨z', hz'⟩ : ∃ z' : ℤ, ∀ q : primesSubringMonomial p, q.1.1 = l → ‖(z' : ℚ_[q.1.1]) - y q‖ ≤ ‖(l : ℚ_[q.1.1])‖ := by
      by_cases c : ∃ q : primesSubringMonomial p, q.1.1 = l
      · obtain ⟨q, rfl⟩ := c
        obtain ⟨z', e⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨y q, y1Impl q⟩ : ℤ_[q.1.1]) (valuePos_20 q hl.pos)
        refine ⟨z', fun q' c => ?_⟩
        obtain rfl : q' = q := Subtype.ext (Subtype.ext c)
        exact ((dist_eq_norm' _ _).symm.trans_lt e).le
      · exact ⟨0, fun q e => (c ⟨q, e⟩).elim⟩
    refine ⟨z + m * z', fun q => ?_⟩
    rw [hy, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_add_left_eq_sub, ← mul_sub, Nat.cast_mul, norm_mul, norm_mul,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases c : q.1.1 = l
    exacts [hz' q c, (i z' y q (y1Impl q)).trans_eq (valuationIdentity_7 hl ⟨q.1, c⟩).symm]
theorem kMemExistsSingle_2 (h : M ∣ N) (u : k ∈ existsSingle D p N) : k ∈ existsSingle D p M := ⟨u.1, normIff_2.2 fun q => (normIff_2.1 u.2.1 q).mono (oneDivisibility q h), u.2.2⟩
theorem powIdentity_30 (h : a * a⁻¹ = 1) (j : ℕ) : (a⁻¹ * γ * a) ^ j = a⁻¹ * γ ^ j * a := (map_pow (cjImpl (mul_eq_one_comm.1 h) h) γ j).symm
theorem powIdentityMulNonsingInv (h : IsUnitMvPolynomialCondition 1 (a⁻¹ * γ * a)) (j : ℕ) : IsUnitMvPolynomialCondition 1 (a⁻¹ * γ ^ j * a) := by
  obtain ⟨o, u, h1, h2⟩ := h
  rw [← powIdentity_30 (mul_nonsing_inv _ (isUnit_of_mul_isUnit_right (det_mul (a⁻¹ * γ) a ▸ (isUnit_iff_isUnit_det _).1 u))), IsUnitMvPolynomialCondition,
    ← Matrix.inv_pow']
  simp only [Nat.cast_one, one_smul, iffSubZeroCastOne] at h1 h2 ⊢
  exact ⟨o, u.pow j, fun q => (h1 q).pow j, fun q => (h2 q).pow j⟩

variable [Fact p.Prime]
variable (D p) in
theorem idealInclusion (h : m ≠ 0) : ∃ cl : FlipCondition D.n (expAevalIdentity p) → FlipCondition D.n (ZMod m), ∀ a b, SubfieldCoprimeCondition 1 a 0 → SubfieldCoprimeCondition 1 b 0 → cl a = cl b → SubfieldCoprimeCondition m a b := by
  choose! z hz using aevalStrictBound (p := p) h
  have k : ∀ a : FlipCondition D.n (expAevalIdentity p), SubfieldCoprimeCondition 1 a 0 → SubfieldCoprimeCondition m (matrixInProof_10 p (isAlgebraicIff (a.map z))) a := fun a u i j q =>
    (congrArg (fun x => ‖x - a i j q‖) (Rat.cast_intCast _)).trans_le (hz _ (fun q => iffSubZeroCastOne.1 u q i j) q)
  exact ⟨fun a => (a.map z).map Int.cast, fun a b u v e => normIff_2.2 fun q => ((normIff_2.1 (k a u) q).symm.trans (normIff_2.1 (matrixInProof_338 mvPolynomialIsHomogeneous
    fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j).symm) q)).trans (normIff_2.1 (k b v) q)⟩
theorem powMemExistsSingle_2 (h : k ∈ existsSingle D p M) (j : ℕ) : k ^ j ∈ existsSingle D p M := by
  induction j with
  | zero => rw [pow_zero]; exact oneMemExistsSingle
  | succ j ih => rw [pow_succ]; exact mulMemExistsSingle ih h

variable {C : D.BaseBaseIsAlgebraicYData} {e : padicAlgCl D C p} {P Q T P' Q' : Pt e}
def CoprimeMatrixCondition_6 (P Q : Pt e) : Prop := ∃ d α, Nat.Coprime d p ∧ DenEqvCondition D D d α ∧ Q.y = algebraicIndependentEqZero α P.y ∧ Q.a = matrixInProof_10 p α * P.a
theorem eq' (h : Eq P Q) : CoprimeMatrixCondition_6 P Q := let ⟨d, c, α, a, b, f, _⟩ := h; ⟨d, α, c, a, b, f⟩
theorem coprimeOneLeftAdjoinIff_2 (h : Q.y = P.y) (h' : Q.a = P.a) : CoprimeMatrixCondition_6 P Q :=
  ⟨1, 1, Nat.coprime_one_left p, botLtIdentity, h.trans (adjoinIff _).symm, by rw [matrixIdentity_22, one_mul, h']⟩
theorem CoprimeMatrixCondition_6.symm (h : CoprimeMatrixCondition_6 P Q) : CoprimeMatrixCondition_6 Q P := let ⟨d, _, c, a, b, f⟩ := h
  ⟨d, _, c, addIff a, by rw [b, ← mulIdentity_6, mulEqOne_2 a, adjoinIff], by rw [f, ← mul_assoc, matrixEqOne_8 a, one_mul]⟩
theorem CoprimeMatrixCondition_6.trans (h : CoprimeMatrixCondition_6 P Q) (h' : CoprimeMatrixCondition_6 Q T) : CoprimeMatrixCondition_6 P T := let ⟨_, _, c, a, b, f⟩ := h; let ⟨_, _, c', a', b', f'⟩ := h'
  ⟨_, _, c'.mul_left c, mulApplyOfRealAdd a' a, by rw [b', b, mulIdentity_6], by rw [f', f, matrixIdentity_17, mul_assoc]⟩
theorem CoprimeMatrixCondition_6.existsDetNatAbs (h : CoprimeMatrixCondition_6 P Q) (η) : CoprimeMatrixCondition_6 (P.existsDetNatAbs η) (Q.existsDetNatAbs η) := let ⟨d, α, c, a, b, f⟩ := h
  ⟨d, α, c, a, b, (congrArg (· * η) f).trans (mul_assoc _ _ _)⟩
theorem CoprimeMatrixCondition_6.eq (h : CoprimeMatrixCondition_6 P Q) : ∃ E, Eq P ⟨Q.y, Q.a, E⟩ := let ⟨d, α, c, a, b, f⟩ := h
  ⟨P.E * idealEqFinrank α⁻¹, d, c, α, a, b, f, by rw [Matrix.mul_assoc, ← castEqMatrix, mulEqOne_2 a, singleIdentity_4, Matrix.mul_one]⟩
theorem CoprimeMatrixCondition_6.subalgebraSubring (h : CoprimeMatrixCondition_6 P Q) (o : P.SubringLamCondition) : Q.SubringLamCondition := let ⟨_, _, _, a, b, f⟩ := h
  ⟨by rw [b]; exact e.valuationLePow _ _ _ a o.1, by rw [f]; exact mulMemSubgroupZMod (matrixMemSubgroupZMod a) o.2⟩
theorem coprimeOneLeftEq {δ : memPts D.n} (g : δ ∈ D.subMembership 3) (h : Q.y = arithmeticAction δ P.y) (h' : Q.a = matrixInProof_10 p (algebraMapIffMul δ) * P.a) : CoprimeMatrixCondition_6 P Q :=
  ⟨1, _, Nat.coprime_one_left p, subMembershipAddIff g, h.trans (arithmeticActionMulIdentity _ _).symm, h'⟩
theorem polynomialIdentityIffValuation (h : CoprimeMatrixCondition_6 P P') (h' : CoprimeMatrixCondition_6 Q Q') (r : KillingFormToSubmoduleCondition P' Q') : KillingFormToSubmoduleCondition P Q :=
  let ⟨_, _, a, b, c⟩ := r; let ⟨_, a'⟩ := (h.trans (eq' a)).eq; let ⟨_, b'⟩ := (h'.trans (eq' b)).eq
  ⟨_, _, a', b', c⟩
theorem onePosCoprimeOneLeft (r : KillingFormToSubmoduleCondition P Q) : P.SubringLamCondition := by
  obtain ⟨P', Q', a, -, c, h⟩ := r
  obtain ⟨δ, g, ⟨i, s, -⟩, -⟩ := h 1 one_pos (Nat.coprime_one_left p)
  exact ((eq' a).trans (coprimeOneLeftEq (Q := ⟨_, _, P.E⟩) g rfl rfl)).symm.subalgebraSubring ⟨⟨i, s⟩, mulMemSubgroupZMod (matrixMemSubgroupZMod (subMembershipAddIff g)) c.1⟩
theorem mulAssocMulOneMem (o : P.SubringLamCondition) : P.y ∈ D.X := let ⟨_, c⟩ := o.1; c.1
theorem mulIdentity_54 (P : Pt e) (a b) : (P.existsDetNatAbs a).existsDetNatAbs b = P.existsDetNatAbs (a * b) := congrArg (Pt.mk P.y · P.E) (mul_assoc _ _ _)
theorem pIdentity_4 (P : Pt e) : P.existsDetNatAbs 1 = P := congrArg (Pt.mk P.y · P.E) (mul_one _)
theorem matrixIdentity_3 {κ : Type} {x x' : κ → ℂ} (h : IdealIndRenameBindData x x') (j i) : x' j / x' i = x j / x i :=
  let ⟨_, z, e⟩ := h; e ▸ mul_div_mul_left _ _ z
theorem matrixInProof_855 {δ δ' : memPts D.n} (g : δ ∈ D.subMembership 3) (g' : δ' ∈ D.subMembership 3) {y y'} (m : y ∈ D.X) (m' : y' ∈ D.X)
    (h : matrixInProof_3.submoduleAddSubmonoid e.w C 3 0 (arithmeticAction δ y) (arithmeticAction δ' y')) : matrixInProof_3.submoduleAddSubmonoid e.w C 3 0 y y' := by
  have k : ∀ δ ∈ D.subMembership 3, ∀ y ∈ D.X, ∀ i, matrixInProof_3.HasDerivAtCondition e.w C i (arithmeticAction δ y) → matrixInProof_3.HasDerivAtCondition e.w C i y ∧
      ∀ j, C.θ 3 (arithmeticAction δ y) j / C.θ 3 (arithmeticAction δ y) i = C.θ 3 y j / C.θ 3 y i := fun δ g y m i ⟨a, b, c, f⟩ => by
    have r := fun j => matrixIdentity_3 (((C.base 3 three_pos dvd_rfl).1.sep y m _ a).2 ⟨δ, g, rfl⟩) j i
    simp only [r] at c f
    exact ⟨⟨m, fun z => one_ne_zero ((div_self b).symm.trans ((r i).trans (by rw [z, zero_div]))), c, f⟩, r⟩
  obtain ⟨i, a, b, c⟩ := (e.oneLtLog.red _ _).1 h
  simp only [(k δ g y m i a).2, (k δ' g' y' m' i b).2] at c
  exact (e.oneLtLog.red _ _).2 ⟨i, (k δ g y m i a).1, (k δ' g' y' m' i b).1, c⟩
def frameInProof (P P' : Pt e) : Prop := ∃ u u', C.SrcTgtCoreConditionToRData e.v.σ P.y P'.y u ∧ subfieldInProof_3 u u' ∧ P'.a = u' * P.a
theorem frameInProof.existsDetNatAbs (h : frameInProof P P') (η) : frameInProof (P.existsDetNatAbs η) (P'.existsDetNatAbs η) := let ⟨u, u', a, b, c⟩ := h
  ⟨u, u', a, b, (congrArg (· * η) c).trans (mul_assoc _ _ _)⟩
theorem isLocalRingIffValuation_2 {V : ValuationSubring ℂ} (x y : V) : IsLocalRing.residue V x = IsLocalRing.residue V y ↔ V.valuation (x - y : ℂ) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]; rfl
omit [Fact p.Prime] in
theorem isLocalRingIdentity_2 (e : Loc p) (x : e.w.V) (j : ℕ) : ∃ m : (e.v.σ ^ j) x ∈ e.w.V,
    IsLocalRing.residue _ (⟨_, m⟩ : e.w.V) = IsLocalRing.residue _ x ^ p ^ j := by
  induction j with
  | zero => exact ⟨x.2, (pow_one _).symm⟩
  | succ j ih =>
    obtain ⟨m, h⟩ := ih
    rw [pow_succ', pow_succ p, pow_mul, ← h, ← map_pow]
    exact ⟨(e.valuationLePow_2 _).2 ((e.v.fr _).1.trans_le ((e.valuationLePow_2 _).1 m)), (isLocalRingIffValuation_2 _ _).2 (traceEqSum e _ m)⟩

variable (h3 : 3 < p)
include h3
theorem adjugateMatrix_2 (u : a ∈ existsSingle D p 1) (v : b ∈ existsSingle D p 1) (h : SubfieldCoprimeCondition m a b) : a * b⁻¹ ∈ existsSingle D p m :=
  have w := mulMemExistsSingle u (existsSingleMembership h3 v)
  ⟨w.1, normIff_2.2 fun q => by
    rw [← mulEqOne_4 h3 v.1, ← sub_mul, ← mul_one ‖_‖]; exact (normIff_2.1 h q).mul (iffSubZeroCastOne.1 v.2.2 q) (norm_nonneg _) one_pos.le, w.2.2⟩
theorem mulMemExistsSingle_3 (u : t ∈ subgroupZMod D p) (u' : t' ∈ subgroupZMod D p) (h : IsUnitMvPolynomialCondition N t) (h' : IsUnitMvPolynomialCondition N t') (c : SubfieldCoprimeCondition (3 * N ^ 2) ((N : expAevalIdentity p) • t) ((N : expAevalIdentity p) • t'))
    (v : κ ∈ existsSingle D p (3 * N ^ 2)) : t * κ * t'⁻¹ ∈ existsSingle D p 3 := by
  have k : ∀ t t' κ : FlipCondition D.n (expAevalIdentity p), t' ∈ subgroupZMod D p → IsUnitMvPolynomialCondition N t → IsUnitMvPolynomialCondition N t' → κ ∈ existsSingle D p (3 * N ^ 2) → ∀ q : primesSubringMonomial p,
      PosLinMonLinData q ‖((3 * N ^ 2 : ℕ) : ℚ_[q.1.1])‖ ((N : expAevalIdentity p) • t - (N : expAevalIdentity p) • t') → PosLinMonLinData q ‖((3 : ℕ) : ℚ_[q.1.1])‖ (t * κ * t'⁻¹ - 1) := by
    intro t t' κ u' h h' v q c
    have o := valuePos_20 q h.1
    have c' : PosLinMonLinData q (‖(N : ℚ_[q.1.1])‖⁻¹ * ‖((3 * N ^ 2 : ℕ) : ℚ_[q.1.1])‖) (t - t') := fun i j => by
      rw [le_inv_mul_iff₀ o, ← norm_mul]
      rw [← smul_sub] at c
      exact c i j
    have := ((((detIff h.1).1 h.2.2.1 q).mul (normIff_2.1 v.2.1 q) (by positivity) (norm_nonneg _)).add c').mul
      ((detIff h.1).1 h'.2.2.2 q) (by positivity) (by positivity)
    rw [mul_sub, mul_one, sub_add_sub_cancel, sub_mul, mulEqOne_4 h3 u'] at this
    exact this.mono (le_of_eq (by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; field_simp))
  refine ⟨mulMemSubgroupZMod (mulMemSubgroupZMod u v.1) (mulEqSubgroupZMod h3 u').2, normIff_2.2 fun q => k _ _ _ u' h h' v q (normIff_2.1 c q), iffSubZeroCastOne.2 fun q => ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (mulEqOne_4 h3 u'), ← mul_assoc]
  exact (k _ _ _ u h' h (existsSingleMembership h3 v) q (normIff_2.1 c q).symm).subAddCancelMono (normLeHouse q 3) outEqF
theorem factorialMemExistsSingle (g : γ ∈ subgroupZMod D p) (h : ∀ j, IsUnitMvPolynomialCondition N (γ ^ j)) : γ ^ ((3 * N ^ 2) ^ (D.n * D.n)).factorial ∈ existsSingle D p 3 := by
  haveI : NeZero (3 * N ^ 2) := ⟨(mul_pos three_pos (pow_pos (h 0).1 2)).ne'⟩
  obtain ⟨cl, hc⟩ := idealInclusion D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, n, c⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin ((3 * N ^ 2) ^ (D.n * D.n) + 1) =>
    cl ((N : expAevalIdentity p) • γ ^ i.1)) (by simp [Matrix, pow_mul])
  generalize (3 * N ^ 2) ^ (D.n * D.n) = K at i j n c
  wlog l : j < i generalizing i j
  · exact this j i n.symm c.symm (n.lt_or_gt.resolve_right l)
  obtain ⟨s, hs⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ i.2))
  have := mulMemExistsSingle_3 h3 (powMemSubgroupZMod g _) (powMemSubgroupZMod g _) (h _) (h _) (hc _ _ (h _).2.2.1 (h _).2.2.1 c) oneMemExistsSingle
  rw [mul_one, ← pow_sub_mul_pow γ (le_of_lt l : j.1 ≤ i.1), mul_assoc, mulEqOne_4 h3 (powMemSubgroupZMod g _), mul_one] at this
  rw [hs, pow_mul]
  exact powMemExistsSingle_2 this s
theorem arithmeticActionIdentity_155 (h : CoprimeMatrixCondition_6 P Q) (u : P.a ∈ existsSingle D p 3) (v : Q.a ∈ existsSingle D p 3) : ∃ δ ∈ D.subMembership 3, Q.y = arithmeticAction δ P.y := by
  obtain ⟨d, α, c, a, b, f⟩ := h
  have := mulMemExistsSingle v (existsSingleMembership h3 u)
  rw [f, mul_assoc, mulEqOne_4 h3 u.1, mul_one] at this
  obtain ⟨δ, g, rfl⟩ := ratLog a c three_pos (c3Impl h3) this
  exact ⟨δ, g, b.trans (arithmeticActionMulIdentity _ _)⟩
theorem existsMemPts (r : KillingFormToSubmoduleCondition P Q) (u : P.a ∈ existsSingle D p 3) (v : Q.a ∈ existsSingle D p 3) (m : Q.y ∈ D.X) : matrixInProof_3.submoduleAddSubmonoid e.w C 3 0 P.y Q.y := by
  have o := mulAssocMulOneMem (onePosCoprimeOneLeft r)
  obtain ⟨P', Q', a, b, c, h⟩ := r
  have := mulMemExistsSingle (kMemExistsSingle h3 (k := Q'.a * P'.a⁻¹) fun M m l => (h M m l).imp fun δ g => ⟨g.1, normIff_2.2 fun q => by
    have := ((normIff_2.1 g.2.2 q).mono (oneDivisibility q (dvd_mul_left M 3))).mul (iffSubZeroCastOne.1 c.2.2 q) (norm_nonneg _) one_pos.le
    rwa [mul_one, sub_mul, mul_assoc, mulEqOne_4 h3 c.1, mul_one] at this⟩) c
  rw [mul_assoc, mulEqOne_5 h3 c.1, mul_one] at this
  obtain ⟨δ, g, s, -⟩ := h 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨δ₁, g₁, e₁⟩ := arithmeticActionIdentity_155 h3 (eq' a) u c
  obtain ⟨δ₂, g₂, e₂⟩ := arithmeticActionIdentity_155 h3 (eq' b) v this
  rw [e₁, e₂, ← arithmeticActionMulIdentity, ← arithmeticActionMulIdentity δ₁, ← mulIdentity_6, ← mulIdentity_35, arithmeticActionMulIdentity] at s
  exact matrixInProof_855 (mul_mem g g₁) g₂ o m s
theorem existsMatrixFrame (o : P.SubringLamCondition) : ∃ P', frameInProof P P' ∧ (P.a ∈ existsSingle D p 3 → P'.a ∈ existsSingle D p 3) ∧ IdealIndRenameBindData (fun i => e.v.σ (C.θ 3 P.y i)) (C.θ 3 P'.y) :=
  let ⟨y, u, m, c⟩ := existsThreePosDvdRfl_2 e (mulAssocMulOneMem o); let ⟨u', a, b⟩ := existsExistsSingleSubfield h3 e m
  ⟨⟨y, u' * P.a, P.E⟩, ⟨u, u', m, b, rfl⟩, mulMemExistsSingle a, c⟩
theorem subgroupZModOneMem (h : frameInProof P P') (h' : frameInProof P Q') : CoprimeMatrixCondition_6 P' Q' := by
  obtain ⟨u, u', a, b, c⟩ := h
  obtain ⟨v, v', a', b', c'⟩ := h'
  obtain ⟨δ, g, e1, e2⟩ := (AdelicGaloisAction.matrixEqZero_4 D (AdelicGaloisAction.linExpSym C) _ _ _ _ a).2.1 1 (one_mem _) _ v (by
    rw [← arithmeticActionMulIdentity, show algebraMapIffMul (1 : memPts D.n) = 1 from L.idealIdentityEqOne, adjoinIff]; exact a')
  refine coprimeOneLeftEq g e1 (c'.trans (by
    rw [c, ← mul_assoc]
    refine congrArg (· * _) (aEqB_6 mvPolynomialIsHomogeneous h3 fun M l => normIff_2.2 fun q => ?_)
    have := normIff_2.1 (matrixInProof_338 mvPolynomialIsHomogeneous (e2 M l.1)) q
    rw [Units.val_one, mul_one, mulIdentity_7, matrixIdentity_17] at this
    exact ((normIff_2.1 (b' M l.1 l.2.2) q).symm.trans this).trans ((haPowZero (norm_nonneg _)).coeffMemW (normIff_2.1 (b M l.1 l.2.2) q)
      (norm_nonneg _) (matrixInProof_126 _) b.int)))

end PureShimura.PadicFrobenius.B
