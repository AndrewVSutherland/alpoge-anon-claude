import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubalgebraDerivationCondition
import P.PadicFrobeniusMethod.WeightSupportedMatrices.IntMulEqOneComm
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.K
open Matrix Dt Filter
open L (idealIdentityIdentity_2 idealIdentityIdentity idealIdentityEqOne)
open SubgroupZModCondition (subringInProof Eqv isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
variable {D : Dt} {p d d' M n : ℕ} {α β : FlipCondition D.n ℚ} {a b k : FlipCondition D.n (expAevalIdentity p)} {q : primesSubringMonomial p}
theorem isIntegralIffPolynomial {α : FlipCondition n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, isAlgebraicIff A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem addIff_2 : DenEqvCondition D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, isAlgebraicIff A = (d : ℚ) • α) ∧
    ∃ A, isAlgebraicIff A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨isIntegralIffPolynomial.2 h4 i j, isIntegralIffPolynomial.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, isIntegralIffPolynomial.1 fun i j => (h4 i j).1, isIntegralIffPolynomial.1 fun i j => (h4 j i).2⟩
theorem mulEqOne_3 (h : DenEqvCondition D D d α) : α * α⁻¹ = 1 := (addIff_2.1 h).2.1
theorem mulEqOne_2 (h : DenEqvCondition D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (mulEqOne_3 h)
theorem addIff (h : DenEqvCondition D D d α) : DenEqvCondition D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := addIff_2.1 h
  exact ⟨h0, h3, _, h2, h1, mulEqOne_2 h, fun i j => ⟨isIntegralIffPolynomial.2 h5 i j, isIntegralIffPolynomial.2 h4 j i⟩⟩
theorem mulApplyOfRealAdd (h : DenEqvCondition D D d α) (h' : DenEqvCondition D D d' β) : DenEqvCondition D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := addIff_2.1 h
  obtain ⟨g0Impl, g1, g2, continuousLinearMapInProof, ⟨A', subgroupInProof_2⟩, B', decayLog⟩ := addIff_2.1 h'
  rw [addIff_2, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 g0Impl, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], mulEqAntidiagonal h2 g2, mulEqAntidiagonal continuousLinearMapInProof h3,
    ⟨A * A', by rw [mulIdentity_7, h4, subgroupInProof_2, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [mulIdentity_7, h5, decayLog, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem mulOneMatrix (h : 0 < d) : DenEqvCondition D D d 1 := ⟨h, mvPowerSeriesIdentity_3, 1, mvPowerSeriesIdentity_3, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem subMembershipIff {γ : memPts D.n} : γ ∈ D.subMembership M ↔ ArithmeticActionCondition_2 D.L D.y₀ γ ∧ expSym M γ.1 1 := (L.canonicalHeights D M).1 γ
theorem mulIdentity_35 (γ δ : memPts n) : algebraMapIffMul (γ * δ) = algebraMapIffMul γ * algebraMapIffMul δ := idealIdentityIdentity_2 γ δ
theorem invEqRightInvMemPtsEq (γ : memPts n) : (algebraMapIffMul γ)⁻¹ = algebraMapIffMul γ⁻¹ := inv_eq_right_inv (idealIdentityIdentity γ).1
theorem arithmeticActionMulIdentity (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : algebraicIndependentEqZero (algebraMapIffMul γ) y = arithmeticAction γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem castInProof_4 (γ : memPts n) : idealEqFinrank (algebraMapIffMul γ) = γ.1.map (Int.cast : ℤ → ℂ) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem castEqMatrix (α β : FlipCondition n ℚ) : idealEqFinrank (α * β) = idealEqFinrank α * idealEqFinrank β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem singleIdentity_4 : idealEqFinrank (1 : FlipCondition n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem subMembershipAddIff {γ : memPts D.n} (h : γ ∈ D.subMembership M) : DenEqvCondition D D 1 (algebraMapIffMul γ) := by
  have k : ∀ γ ∈ D.subMembership M, D.Hom D (algebraMapIffMul γ) := fun γ h => ((L.canonicalHeights D M).2 γ (subMembershipIff.1 h).1).2.2
  rw [addIff_2, invEqRightInvMemPtsEq, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (idealIdentityIdentity γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem subMembershipLePow {M' : ℕ} (h : M ∣ M') : D.subMembership M' ≤ D.subMembership M := fun _ u =>
  subMembershipIff.2 ⟨(subMembershipIff.1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((subMembershipIff.1 u).2 i j)⟩
theorem injectiveInProof_5 : Function.Injective (isAlgebraicIff : FlipCondition n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem matrixEqOne_5 : isAlgebraicIff (1 : FlipCondition n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem invMemNonunitsIff (h : DenEqvCondition D D d α) {A B : FlipCondition D.n ℤ} (e : isAlgebraicIff A = α) (e' : isAlgebraicIff B = α⁻¹) : ∃ γ, ArithmeticActionCondition_2 D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := addIff_2.1 h
  have i : A * B = 1 := injectiveInProof_5 (by rw [mulIdentity_7, e, e', h1, matrixEqOne_5])
  let γ : memPts D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, arithmeticAction γ y = algebraicIndependentEqZero α y := fun y => e ▸ (arithmeticActionMulIdentity γ y).symm
  have z : ∀ x, isAlgebraicIff (ad D.L ℤ x) = ad D.L ℚ (zeroLocusGt x) := fun x => by
    ext i j; simp [isAlgebraicIff, ad, zeroLocusGt, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, ⟨fun x => injectiveInProof_5 ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((mulIdentity_6 _ _ y).symm.trans (by rw [h1, adjoinIff]))⟩⟩, rfl⟩
  rw [mulIdentity_7, mulIdentity_7, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem mulIdentity_362 (h : DenEqvCondition D D d α) {δ : memPts D.n} (u : δ ∈ D.subMembership (M * d ^ 2)) : ∃ γ ∈ D.subMembership M, algebraMapIffMul γ = α⁻¹ * algebraMapIffMul δ * α := by
  obtain ⟨-, h1, -, -, ⟨A, h4⟩, B, h5⟩ := addIff_2.1 h
  have k : ∀ δ ∈ D.subMembership (M * d ^ 2), ∃ Z : FlipCondition D.n ℤ, isAlgebraicIff (1 + (M : ℤ) • Z) = α⁻¹ * algebraMapIffMul δ * α := fun δ u => by
    choose Z hZImpl using (subMembershipIff.1 u).2
    have e : algebraMapIffMul δ = 1 + ((M : ℚ) * d ^ 2) • isAlgebraicIff (of Z) := Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (hZImpl i j)
      rw [← matrixEqOne_5]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, algebraMapIffMul, isAlgebraicIff, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this
    refine ⟨B * of Z * A, (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, map_mul, e, mul_add, add_mul, mul_one, mulEqOne_2 h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (isAlgebraicIff B * isAlgebraicIff (of Z) * isAlgebraicIff A) = _
    simp only [h4, h5, smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast, pow_two]
  obtain ⟨Z, e⟩ := k δ u
  obtain ⟨Z', e'⟩ := k _ (inv_mem u)
  obtain ⟨γ, g1, g2⟩ := invMemNonunitsIff (mulApplyOfRealAdd (mulApplyOfRealAdd (addIff h) (subMembershipAddIff u)) h) e (e'.trans (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, invEqRightInvMemPtsEq, inv_eq_left_inv h1, mul_assoc]))
  exact ⟨γ, subMembershipIff.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, (congrArg isAlgebraicIff g2).trans e⟩
theorem matrixEqOne_13 (h : DenEqvCondition D D d α) : matrixInProof_10 p α * matrixInProof_10 p α⁻¹ = 1 := by rw [← matrixIdentity_17, mulEqOne_3 h, matrixIdentity_22]
theorem matrixEqOne_8 (h : DenEqvCondition D D d α) : matrixInProof_10 p α⁻¹ * matrixInProof_10 p α = 1 := mul_eq_one_comm.1 (matrixEqOne_13 h)
theorem matrixIdentity_45 (h : DenEqvCondition D D d α) : (matrixInProof_10 p α)⁻¹ = matrixInProof_10 p α⁻¹ := inv_eq_right_inv (matrixEqOne_13 h)
theorem valuePos_20 (q : primesSubringMonomial p) (h : 0 < d) : 0 < ‖(d : ℚ_[q.1.1])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 h.ne')
theorem matrixInProof_229 (h : DenEqvCondition D D d α) : PosLinMonLinData q ‖(d : ℚ_[q.1.1])‖⁻¹ (matrixInProof_10 p α) := fun i j => by
  obtain ⟨h0, -, -, -, ⟨A, e⟩, -⟩ := addIff_2.1 h
  have := matrixInProof_126 (q := q) A i j
  rw [e] at this
  rw [← mul_one ‖_‖⁻¹, le_inv_mul_iff₀ (valuePos_20 q h0), ← norm_mul]
  exact (congrArg norm (show _ = (((d : ℚ) * α i j : ℚ) : ℚ_[q.1.1]) by push_cast; rfl)).trans_le this
theorem iffSubZeroCastOne : SubfieldCoprimeCondition 1 a 0 ↔ ∀ q, PosLinMonLinData q 1 a := by simp only [normIff_2, sub_zero, Nat.cast_one, norm_one]
theorem onePosOneMul {a' b' : FlipCondition D.n (expAevalIdentity p)} {r : ℝ} (h : PosLinMonLinData q r (a - b)) (tendstoGtAtTop : 0 ≤ r) (e : a' * a = 1) (e' : b * b' = 1)
    (i : PosLinMonLinData q 1 a') (i' : PosLinMonLinData q 1 b') : PosLinMonLinData q r (a' - b') := by
  have := (i.mul h.symm one_pos.le tendstoGtAtTop).mul i' (by positivity) one_pos.le
  rwa [one_mul, mul_one, mul_sub, e, sub_mul, mul_assoc, e', mul_one, one_mul] at this
theorem matrixInProof_200 {γ : memPts D.n} (h : γ ∈ D.subMembership M) (hp : p.Prime) : SubfieldCoprimeCondition M (matrixInProof_10 p (algebraMapIffMul γ)) 1 := by
  choose Z hZImpl using (subMembershipIff.1 h).2
  rw [← matrixIdentity_22, ← matrixEqOne_5]
  exact matrixInProof_124 hp ⟨0, of Z, Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (hZImpl i j)
    simp only [pow_zero, one_smul, Matrix.sub_apply, Matrix.smul_apply, algebraMapIffMul, isAlgebraicIff, map_apply, of_apply, smul_eq_mul] at this ⊢
    push_cast at this
    exact (one_mul _).trans this⟩
theorem isRelPrimeBind (hp : p.Prime) (q : primesSubringMonomial p) (j : ℕ) : (q.1.1 ^ j).Coprime p := ((Nat.coprime_primes q.1.2 hp).2 q.2).pow_left j
theorem mvPolynomialIffHyperfilter (hp : p.Prime) (u : ℕ → FlipCondition n (expAevalIdentity p)) (h : ∀ M M', 0 < M' → M'.Coprime p → M ∣ M' → SubfieldCoprimeCondition M (u M) (u M')) :
    ∃ a, ∀ M, 0 < M → M.Coprime p → SubfieldCoprimeCondition M (u M) a := by
  have k : ∀ i j (q : primesSubringMonomial p), ∃ x, ∀ M, 0 < M → M.Coprime p → ‖u M i j q - x‖ ≤ ‖(M : ℚ_[q.1.1])‖ := fun i j q => by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := q.1.1))
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun m => u (q.1.1 ^ m) i j q) _
      (fun m m' l => (dist_eq_norm _ _).trans_le ((h _ _ (pow_pos q.1.2.pos _) (isRelPrimeBind hp q m') (pow_dvd_pow _ l) i j q).trans_eq
        (by rw [Nat.cast_pow, norm_pow]))) t)
    refine ⟨x, fun M m0 c => le_of_tendsto (hx.const_sub _).norm ((t.eventually_le_const (valuePos_20 q m0)).mono fun m l => ?_)⟩
    have o := Nat.mul_pos m0 (pow_pos q.1.2.pos m)
    have c' := c.mul_left (isRelPrimeBind hp q m)
    exact (normIff_2.1 (h _ _ o c' (Dvd.intro _ rfl)) q).trans ((normIff_2.1 (h _ _ o c' (Dvd.intro_left _ rfl)) q).symm.mono
      (by rwa [Nat.cast_pow, norm_pow])) i j
  choose x hx using k
  exact ⟨of x, fun M a b i j q => hx i j q M a b⟩
theorem zMemRange (hp : p.Prime) (h : 0 < d) : ∃ d' : ℕ, 0 < d' ∧ d'.Coprime p ∧ d' ≤ d ∧
    ∀ q : primesSubringMonomial p, ‖(d' : ℚ_[q.1.1])‖ = ‖(d : ℚ_[q.1.1])‖ := by
  obtain ⟨j, d', c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h.ne' p hp.ne_one
  exact ⟨d', Nat.pos_of_mul_pos_left h, (hp.coprime_iff_not_dvd.2 c).symm, Nat.le_mul_of_pos_left _ (pow_pos hp.pos j),
    fun q => by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, valuationIdentity_7 hp, one_pow, one_mul]⟩

variable (D p) in
def submoduleResidueField : Set (FlipCondition D.n (expAevalIdentity p)) := {k | ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.subMembership 3, SubfieldCoprimeCondition M (matrixInProof_10 p (algebraMapIffMul γ)) k}
theorem matrixInProof_127 (γ : memPts n) : PosLinMonLinData q 1 (matrixInProof_10 p (algebraMapIffMul γ)) := matrixInProof_126 γ.1
theorem tMembership_2 (h : k ∈ submoduleResidueField D p) : PosLinMonLinData q 1 k :=
  let ⟨γ, _, e⟩ := h 1 one_pos (Nat.coprime_one_left p); (normIff_2.1 e q).symm.subAddCancelMono (normLeHouse q 1) (matrixInProof_127 γ)
theorem matrixMembership_2 {γ : memPts D.n} (h : γ ∈ D.subMembership 3) : matrixInProof_10 p (algebraMapIffMul γ) ∈ submoduleResidueField D p := fun _ _ _ =>
  ⟨γ, h, normIff_2.2 fun _ => haPowZero (norm_nonneg _)⟩
theorem powZeroTransLeMem : 1 ∈ submoduleResidueField D p := by simpa only [show algebraMapIffMul (1 : memPts D.n) = 1 from idealIdentityEqOne, matrixIdentity_22] using matrixMembership_2 (p := p) (D.subMembership 3).one_mem
theorem mulIdentity_226 (h : a ∈ submoduleResidueField D p) (h' : b ∈ submoduleResidueField D p) : a * b ∈ submoduleResidueField D p := fun M m c =>
  let ⟨γ, u, e⟩ := h M m c; let ⟨δ, v, e'⟩ := h' M m c
  ⟨γ * δ, mul_mem u v, normIff_2.2 fun q => by
    rw [mulIdentity_35, matrixIdentity_17]; exact (normIff_2.1 e q).coeffMemW (normIff_2.1 e' q) (norm_nonneg _) (matrixInProof_127 γ) (tMembership_2 h')⟩
theorem kMemSubgroupZMod (h : k ∈ submoduleResidueField D p) : k ∈ subgroupZMod D p := ⟨1, 1, k, botLtIdentity, by rw [matrixIdentity_22, one_mul], h⟩
theorem matrixMemSubgroupZMod (h : DenEqvCondition D D d α) : matrixInProof_10 p α ∈ subgroupZMod D p := ⟨d, α, 1, h, (mul_one _).symm, powZeroTransLeMem⟩
variable [Fact p.Prime]
theorem mvPolynomialIsHomogeneous : p.Prime := Fact.out
theorem existsAlgebraicNumbers (h : DenEqvCondition D D d α) (u : k ∈ submoduleResidueField D p) : ∃ γ ∈ D.subMembership 3, ∃ k' ∈ submoduleResidueField D p, k * matrixInProof_10 p α = matrixInProof_10 p (algebraMapIffMul γ * α) * k' := by
  haveI : NeZero (3 * d ^ 2) := ⟨(mul_pos three_pos (pow_pos h.1 2)).ne'⟩
  let f := (Int.castRingHom (ZMod (3 * d ^ 2))).mapMatrix (m := Fin D.n)
  obtain ⟨r, hr⟩ : ∃ r, ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.subMembership 3, f γ.1 = r ∧ SubfieldCoprimeCondition M (matrixInProof_10 p (algebraMapIffMul γ)) k := by
    by_contra! z
    choose m m0 matrixInProof_8 z using z
    obtain ⟨γ, v, e⟩ := u (∏ r, m r) (Finset.prod_pos fun r _ => m0 r) (Nat.Coprime.prod_left fun r _ => matrixInProof_8 r)
    exact z _ γ v rfl (normIff_2.2 fun q => (normIff_2.1 e q).mono (oneDivisibility q (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))))
  obtain ⟨γ, v, rfl, -⟩ := hr 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨d', d0, supportEqUpdate, -, totalDegreeIffEval⟩ := zMemRange (p := p) mvPolynomialIsHomogeneous h.1
  refine ⟨γ, v, matrixInProof_10 p α⁻¹ * (matrixInProof_10 p (algebraMapIffMul γ⁻¹) * k) * matrixInProof_10 p α, fun M m c => ?_, by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← matrixIdentity_17, ← matrixIdentity_17, mul_assoc _ α, mulEqOne_3 h, mul_one, ← invEqRightInvMemPtsEq, mulEqOne_3 (subMembershipAddIff v), matrixIdentity_22,
      one_mul]⟩
  obtain ⟨δ, w, e, e'⟩ := hr (M * d' ^ 2) (by positivity) (c.mul_left (supportEqUpdate.pow_left 2))
  obtain ⟨γ', v', g⟩ := mulIdentity_362 h (M := 3) (δ := γ⁻¹ * δ) (subMembershipIff.2 ⟨(subMembershipIff.1 (mul_mem (inv_mem v) w)).1, fun i j =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ (show f _ = 0 by
      rw [map_sub, Units.val_mul, map_mul, e, ← map_mul, Units.inv_mul, sub_self]) i j)⟩)
  refine ⟨γ', v', normIff_2.2 fun q => ?_⟩
  rw [g, matrixIdentity_17, matrixIdentity_17, mulIdentity_35, matrixIdentity_17, ← sub_mul, ← mul_sub, ← mul_sub]
  have := (valuePos_20 q h.1).ne'
  exact (((matrixInProof_229 (addIff h)).mul ((matrixInProof_127 γ⁻¹).mul (normIff_2.1 e' q) one_pos.le (norm_nonneg _)) (by positivity) (by positivity)).mul
    (matrixInProof_229 h) (by positivity) (by positivity)).mono (le_of_eq (by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, totalDegreeIffEval]; field_simp))
theorem mulMemSubgroupZMod (h : a ∈ subgroupZMod D p) (h' : b ∈ subgroupZMod D p) : a * b ∈ subgroupZMod D p := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨d', β, k', g1, rfl, g2⟩ := h'
  obtain ⟨γ, v, k'', w, e⟩ := existsAlgebraicNumbers g1 h2
  exact ⟨_, _, _, mulApplyOfRealAdd h1 (mulApplyOfRealAdd (subMembershipAddIff v) g1), by rw [mul_assoc, ← mul_assoc k, e, matrixIdentity_17 α, mul_assoc, mul_assoc], mulIdentity_226 w g2⟩
theorem existsSingleNormNonneg (h : k ∈ existsSingle D p M) : PosLinMonLinData q 1 k := (normIff_2.1 h.2.1 q).subAddCancelMono (normLeHouse q M) outEqF
theorem oneMemExistsSingle : 1 ∈ existsSingle D p M := ⟨kMemSubgroupZMod powZeroTransLeMem, normIff_2.2 fun _ => haPowZero (norm_nonneg _), iffSubZeroCastOne.2 fun _ => by
  rw [_root_.inv_one]; exact outEqF⟩
theorem mulMemExistsSingle (h : a ∈ existsSingle D p M) (h' : b ∈ existsSingle D p M) : a * b ∈ existsSingle D p M :=
  ⟨mulMemSubgroupZMod h.1 h'.1, normIff_2.2 fun q => by
    simpa only [mul_one] using (normIff_2.1 h.2.1 q).coeffMemW (normIff_2.1 h'.2.1 q) (norm_nonneg _) (existsSingleNormNonneg h) outEqF,
    iffSubZeroCastOne.2 fun q => by rw [Matrix.mul_inv_rev]; exact (iffSubZeroCastOne.1 h'.2.2 q).valuationIdentity_13 (iffSubZeroCastOne.1 h.2.2 q)⟩
theorem matrixMemExistsSingle {j : ℕ} (h : DenEqvCondition D D (p ^ j) β) (e : matrixInProof_3.Eqv p 3 β 1) : matrixInProof_10 p β ∈ existsSingle D p 3 :=
  ⟨matrixMemSubgroupZMod h, by rw [← matrixIdentity_22]; exact matrixInProof_124 mvPolynomialIsHomogeneous e, iffSubZeroCastOne.2 fun q => by
    rw [matrixIdentity_45 h]; exact (matrixInProof_229 (addIff h)).mono (by rw [Nat.cast_pow, norm_pow, valuationIdentity_7 mvPolynomialIsHomogeneous, one_pow, _root_.inv_one])⟩
variable (h3 : 3 < p)
include h3
theorem c3Impl : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three mvPolynomialIsHomogeneous).2 h3.ne
theorem mulEqOne_60 (h : k ∈ submoduleResidueField D p) : ∃ k' ∈ submoduleResidueField D p, k * k' = 1 := by
  choose! γ v e using h
  have i : ∀ γ : memPts D.n, matrixInProof_10 p (algebraMapIffMul γ) * matrixInProof_10 p (algebraMapIffMul γ⁻¹) = 1 := fun γ => by
    rw [← matrixIdentity_17, show algebraMapIffMul γ * algebraMapIffMul γ⁻¹ = 1 from (idealIdentityIdentity γ).1, matrixIdentity_22]
  obtain ⟨k', e'⟩ := mvPolynomialIffHyperfilter mvPolynomialIsHomogeneous (fun M => matrixInProof_10 p (algebraMapIffMul (γ M)⁻¹)) fun M M' m c l => normIff_2.2 fun q =>
    onePosOneMul ((normIff_2.1 (e M (Nat.pos_of_dvd_of_pos l m) (c.coprime_dvd_left l)) q).trans ((normIff_2.1 (e M' m c) q).symm.mono
      (oneDivisibility q l))) (norm_nonneg _) (mul_eq_one_comm.1 (i _)) (i _) (matrixInProof_127 _) (matrixInProof_127 _)
  have w : k' ∈ submoduleResidueField D p := fun M m c => ⟨_, inv_mem (v M m c), e' M m c⟩
  exact ⟨k', w, (aEqB_6 mvPolynomialIsHomogeneous h3 fun M l => normIff_2.2 fun q => i (γ M) ▸ (normIff_2.1 (e M l.1 l.2.2) q).coeffMemW
    (normIff_2.1 (e' M l.1 l.2.2) q) (norm_nonneg _) (matrixInProof_127 _) (tMembership_2 w)).symm⟩
theorem kMemExistsSingle (h : k ∈ submoduleResidueField D p) : k ∈ existsSingle D p 3 :=
  let ⟨_, u, e⟩ := h 3 three_pos (c3Impl h3); let ⟨_, w, i⟩ := mulEqOne_60 h3 h
  ⟨kMemSubgroupZMod h, normIff_2.2 fun q => (normIff_2.1 e q).symm.trans (normIff_2.1 (matrixInProof_200 u mvPolynomialIsHomogeneous) q), iffSubZeroCastOne.2 fun _ => inv_eq_right_inv i ▸ tMembership_2 w⟩
theorem mulEqSubgroupZMod (h : a ∈ subgroupZMod D p) : a * a⁻¹ = 1 ∧ a⁻¹ ∈ subgroupZMod D p := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨k', w, i⟩ := mulEqOne_60 h3 h2
  rw [Matrix.mul_inv_rev, inv_eq_right_inv i, matrixIdentity_45 h1]
  exact ⟨by rw [mul_assoc, ← mul_assoc k, i, one_mul, matrixEqOne_13 h1], mulMemSubgroupZMod (kMemSubgroupZMod w) (matrixMemSubgroupZMod (addIff h1))⟩
theorem mulEqOne_4 (h : a ∈ subgroupZMod D p) : a * a⁻¹ = 1 := (mulEqSubgroupZMod h3 h).1
theorem mulEqOne_5 (h : a ∈ subgroupZMod D p) : a⁻¹ * a = 1 := mul_eq_one_comm.1 (mulEqOne_4 h3 h)
theorem existsSingleMembership (h : k ∈ existsSingle D p M) : k⁻¹ ∈ existsSingle D p M :=
  ⟨(mulEqSubgroupZMod h3 h.1).2, normIff_2.2 fun q => onePosOneMul (normIff_2.1 h.2.1 q) (norm_nonneg _) (mulEqOne_5 h3 h.1) (mul_one 1) (iffSubZeroCastOne.1 h.2.2 q) outEqF,
    iffSubZeroCastOne.2 fun _ => (inv_eq_left_inv (mulEqOne_4 h3 h.1)).symm ▸ existsSingleNormNonneg h⟩
theorem existsNumberFieldFinrank (v : MatrixCoprimeCondition D p) (h : a ∈ subgroupZMod D p) : ∃ d α, Nat.Coprime d p ∧ DenEqvCondition D D d α ∧ matrixInProof_10 p α * a ∈ existsSingle D p 3 := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨d', α', j, β, c, g1, g2, continuousLinearMapInProof, rfl⟩ := v d α h1
  exact ⟨d', _, c, addIff g1, by
    rw [matrixIdentity_17, ← mul_assoc, ← mul_assoc, matrixEqOne_8 g1, one_mul]; exact mulMemExistsSingle (matrixMemExistsSingle g2 continuousLinearMapInProof) (kMemExistsSingle h3 h2)⟩
omit h3 in
theorem ratLog (h : DenEqvCondition D D d α) (c : d.Coprime p) (m : 0 < M) (matrixInProof_8 : M.Coprime p) (u : matrixInProof_10 p α ∈ existsSingle D p M) :
    ∃ γ ∈ D.subMembership M, α = algebraMapIffMul γ := by
  have k : ∀ α : FlipCondition D.n ℚ, (∃ A, isAlgebraicIff A = (d : ℚ) • α) → (∀ q, PosLinMonLinData q 1 (matrixInProof_10 p α)) → ∃ A, isAlgebraicIff A = α := fun α e i => by
    have := isIntegralIffPolynomial (d := 1) (α := α)
    simp only [Nat.cast_one, one_mul, one_smul] at this
    refine this.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => ?_
    by_cases z : l = p
    · obtain ⟨A, e⟩ := e
      have e' : α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h.1.ne'), mul_comm]; exact (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · exact denDivisibility (q := ⟨⟨l, pl⟩, z⟩) (i _ a b) ld
  obtain ⟨-, -, -, -, h4, h5⟩ := addIff_2.1 h
  obtain ⟨A, e⟩ := k α h4 fun _ => existsSingleNormNonneg u
  obtain ⟨B, e'⟩ := k _ h5 fun q => matrixIdentity_45 (p := p) h ▸ iffSubZeroCastOne.1 u.2.2 q
  obtain ⟨γ, g, rfl⟩ := invMemNonunitsIff h e e'
  exact ⟨γ, subMembershipIff.2 ⟨g, expSym_12 m matrixInProof_8 (by rw [e, matrixEqOne_5, matrixIdentity_22]; exact u.2.1)⟩, e.symm⟩

end PureShimura.PadicFrobenius.K
