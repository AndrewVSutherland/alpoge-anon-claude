import P.PadicFrobeniusMethod.WeightSupportedMatrices.PowerSeriesMvPowerSeries
import P.PadicFrobeniusMethod.WeightSupportedMatrices.CoprimeInvEqRightInv
import P.PureShimuraVarieties.DerivativeEstimates.BijMulVecMulVec

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.Q
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.K Filter
open MvPolynomial hiding funext
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction Eqv isAlgebraicIff SubfieldWittVectorCondition dNotMemAdjoin)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open AutomorphicForms.P (subalgebraInProof_6)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p d d' M k κ j : ℕ} {α β : FlipCondition D.n ℚ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} {x : MatrixMvPolynomialCondition D.n ℝ}

theorem isOpenMemTarget (h : DenEqvCondition D D d α) (h' : DenEqvCondition D D d β) {A B : FlipCondition D.n ℤ} (a : isAlgebraicIff A = (d : ℚ) • α) (b : isAlgebraicIff B = (d : ℚ) • β)
    (c : expSym (M * d ^ 2) A B) : ∃ γ ∈ D.subMembership M, α = algebraMapIffMul γ * β := by
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  have k : ∀ {α β : FlipCondition D.n ℚ} {A B : FlipCondition D.n ℤ}, DenEqvCondition D D d β → isAlgebraicIff A = (d : ℚ) • α → isAlgebraicIff B = (d : ℚ) • β → expSym (M * d ^ 2) A B →
      ∃ Z : FlipCondition D.n ℤ, isAlgebraicIff (1 + (M : ℤ) • Z) = α * β⁻¹ := fun {α β A B} h a b c => by
    obtain ⟨B', b'⟩ := (addIff_2.1 h).2.2.2.2.2
    choose Z hZImpl using c
    have e : α = β + ((M : ℚ) * d) • isAlgebraicIff (of Z) := smul_right_injective _ d0 (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (hZImpl i j)
      simp only [smul_add, ← a, ← b]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, isAlgebraicIff, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this)
    refine ⟨of Z * B', (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, e, add_mul, mulEqOne_3 h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (isAlgebraicIff (of Z) * isAlgebraicIff B') = _
    simp only [b', smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast]
  obtain ⟨Z, e⟩ := k h' a b c
  obtain ⟨Z', e'⟩ := k h b a fun i j => dvd_sub_comm.1 (c i j)
  obtain ⟨γ, g1, g2⟩ := invMemNonunitsIff (mulApplyOfRealAdd h (addIff h')) e (e'.trans (by rw [Matrix.mul_inv_rev, inv_eq_left_inv (mulEqOne_3 h')]))
  exact ⟨γ, subMembershipIff.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, by
    rw [show algebraMapIffMul γ = _ from (congrArg isAlgebraicIff g2).trans e, mul_assoc, mulEqOne_2 h', mul_one]⟩
theorem submoduleZModEqAlg (S : Set (FlipCondition D.n ℚ)) (N : ℕ) (inlInr_2 : 0 < N) (A : FlipCondition D.n ℚ → FlipCondition D.n ℤ)
    (h : ∀ α ∈ S, ∀ β ∈ S, expSym N (A α) (A β) → ∃ γ ∈ D.subMembership M, α = algebraMapIffMul γ * β) : ∃ T : Finset (FlipCondition D.n ℚ),
      T.card ≤ N ^ D.n ^ 2 ∧ ↑T ⊆ S ∧ ∀ α ∈ S, ∃! β, β ∈ T ∧ ∃ γ ∈ D.subMembership M, α = algebraMapIffMul γ * β := by
  classical
  have : NeZero N := ⟨inlInr_2.ne'⟩
  let r : Setoid S := ⟨fun α β => ∃ γ ∈ D.subMembership M, α.1 = algebraMapIffMul γ * β.1, fun α => ⟨1, one_mem _, by
    rw [show algebraMapIffMul 1 = 1 from L.idealIdentityEqOne, one_mul]⟩, fun ⟨γ, g, e⟩ => ⟨γ⁻¹, inv_mem g, by
      rw [e, ← mul_assoc, show algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 from (L.idealIdentityIdentity γ).2, one_mul]⟩,
    fun ⟨γ, g, e⟩ ⟨δ, g', e'⟩ => ⟨γ * δ, mul_mem g g', by rw [e, e', mulIdentity_35, mul_assoc]⟩⟩
  have i : Function.Injective fun q : Quotient r => fun i : Fin D.n × Fin D.n => (A q.out.1 i.1 i.2 : ZMod N) :=
    fun q q' e => Quotient.out_equiv_out.1 (h _ q.out.2 _ q'.out.2 fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun e (i, j)).symm)
  have := Fintype.ofInjective _ i
  refine ⟨Finset.univ.image fun q : Quotient r => q.out.1, Finset.card_image_le.trans ((Fintype.card_le_of_injective _ i).trans_eq
    (by simp [pow_two])), fun _ m => ?_, fun α m => ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ⟦⟨α, m⟩⟧),
      r.symm (Quotient.mk_out (s := r) ⟨α, m⟩)⟩, fun _ ⟨a, b⟩ => ?_⟩⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 m
    exact q.out.2
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 a
    rw [(Quotient.sound (s := r) (a := ⟨α, m⟩) b).trans q.out_eq]
theorem addIffEqZeroOrPo : MatrixSubMembershipCondition := fun D d M m => by
  have ch : ∀ d, ∃ A : FlipCondition D.n ℚ → FlipCondition D.n ℤ, ∀ α, DenEqvCondition D D d α → isAlgebraicIff (A α) = (d : ℚ) • α := fun d => by
    choose! A h using fun α (h : DenEqvCondition D D d α) => (addIff_2.1 h).2.2.2.2.1
    exact ⟨A, h⟩
  refine ⟨?_, fun p j κ c => ?_⟩
  · obtain ⟨A, h⟩ := ch d
    obtain rfl | d0 := d.eq_zero_or_pos
    · exact ⟨∅, fun α a => a.1.false.elim⟩
    exact (submoduleZModEqAlg {α | DenEqvCondition D D d α} (M * d ^ 2) (by positivity) A fun α a β b => isOpenMemTarget a b (h α a) (h β b)).imp
      fun T t α a => (t.2.2 α a).exists
  obtain ⟨A, h⟩ := ch (p ^ j)
  obtain d0 | d0 := (p ^ j).eq_zero_or_pos
  · exact ⟨∅, Nat.zero_le _, by simp, fun α a => (a.1.1.ne' d0).elim⟩
  rw [mul_comm 2, pow_mul, pow_mul]
  refine submoduleZModEqAlg _ _ (by positivity) A fun α ⟨a, e⟩ β ⟨b, e'⟩ k => isOpenMemTarget a b (h α a) (h β b) fun r s => ?_
  obtain ⟨i, X, e⟩ := eqvInProof_5 m (normIff_2.2 fun q => (normIff_2.1 e q).trans (normIff_2.1 e' q).symm)
  rw [Nat.cast_mul]
  refine IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.2 ((c.pow_right j).pow_right 2)) (IsCoprime.dvd_of_dvd_mul_left
    (Nat.isCoprime_iff_coprime.2 (c.pow_right i)) ⟨p ^ j * X r s, Int.cast_injective (α := ℚ) ?_⟩) (k r s)
  have e1 := congrFun (congrFun e r) s
  have e3Impl := congrFun (congrFun (h α a) r) s
  have e4 := congrFun (congrFun (h β b) r) s
  simp only [Matrix.sub_apply, Matrix.smul_apply, isAlgebraicIff, map_apply, smul_eq_mul] at e1 e3Impl e4 ⊢
  push_cast at e3Impl e4 ⊢
  linear_combination (p : ℚ) ^ i * (e3Impl - e4) + p ^ j * e1

theorem subsemiringDep_5 (h : DenEqvCondition D D d α) : D.subsemiringDep D α :=
  ⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ (mulEqOne_3 h))).trans (Fintype.card_fin _), rfl, h.2.1⟩
theorem castGtDistinct_2 (cn : AutomorphicForms.BasisAevalIdentityCondition) (h : DenEqvCondition D D d α) (m : x ∈ D.X) : D.castGt (idealEqFinrank α) x ≠ 0 ∧
    ∀ β, D.castGt (idealEqFinrank (β * α)) x = D.castGt (idealEqFinrank β) (algebraicIndependentEqZero α x) * D.castGt (idealEqFinrank α) x := by
  have a : N.IsUnitCondition D (matrixInProof_4 α) := ⟨isUnit_det_of_right_inverse (B := matrixInProof_4 α⁻¹) (by rw [← L.mulIdentity_4, mulEqOne_3 h, L.matrixEqOne]),
    L.matrixIdentity_14 h.2.1⟩
  have := (cn D).1 _ (AdelicGaloisAction.Ab.ofRealInProof_3 a) x m _ (((cn D).2.1 _ ⟨a, h.2.1.2⟩).2 x m)
  rw [show (matrixInProof_4 α).map Complex.ofReal = idealEqFinrank α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
  exact ⟨this.1, fun β => castEqMatrix β α ▸ this.2.1 _⟩
def sNeMass (k : ℕ) (α : FlipCondition D.n ℚ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (x : MatrixMvPolynomialCondition D.n ℝ) : ℂ := f (algebraicIndependentEqZero α x) / D.castGt (idealEqFinrank α) x ^ k
theorem castGtIdentity_8 (cn : AutomorphicForms.BasisAevalIdentityCondition) (h : DenEqvCondition D D d α) (m : x ∈ D.X) : sNeMass k β f (algebraicIndependentEqZero α x) = D.castGt (idealEqFinrank α) x ^ k * sNeMass k (β * α) f x := by
  rw [sNeMass, sNeMass, (castGtDistinct_2 cn h m).2, mulIdentity_6, mul_pow, ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ (castGtDistinct_2 cn h m).1)]
theorem mulIdentity_199 (cn : AutomorphicForms.BasisAevalIdentityCondition) (a : D.subringInProof_4 M k f) {γ : memPts D.n} (g : γ ∈ D.subMembership M) (h : DenEqvCondition D D d α) (m : x ∈ D.X) :
    sNeMass k (algebraMapIffMul γ * α) f x = sNeMass k α f x := by
  rw [sNeMass, sNeMass, (castGtDistinct_2 cn h m).2, mulIdentity_6, arithmeticActionMulIdentity, a.2 γ g (algebraicIndependentEqZero α x) (h.2.1.2 x m), mul_pow, ← castInProof_4,
    mul_div_mul_left _ _ (pow_ne_zero _ (castGtDistinct_2 cn (subMembershipAddIff g) (x := algebraicIndependentEqZero α x) (h.2.1.2 x m)).1)]
theorem subringGtMul (a : D.subringInProof_4 M k f) (b : D.subringInProof_4 M κ g) : D.subringInProof_4 M (k + κ) fun x => f x * g x :=
  ⟨(subalgebraInProof_6 D).mul_mem a.1 b.1, fun γ c y m => by simp only [a.2 γ c y m, b.2 γ c y m]; ring⟩
theorem subringGtPow (a : D.subringInProof_4 M k f) (n : ℕ) : D.subringInProof_4 M (k * n) fun x => f x ^ n :=
  ⟨(subalgebraInProof_6 D).pow_mem a.1 n, fun γ c y m => by simp only [a.2 γ c y m]; ring⟩
theorem subringInProof_38 {M' : ℕ} (a : D.subringInProof_4 M k f) (h : M ∣ M') : D.subringInProof_4 M' k f := ⟨a.1, fun γ c => a.2 γ (subMembershipLePow h c)⟩
theorem subringGt_2 {ι : Type} {θ : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ} (w : mvPolynomialInProof_2.submoduleInProof_3 D M θ k) (i : ι) : D.subringInProof_4 M k fun y => θ y i :=
  mul_one k ▸ (w.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
variable (v : MatrixSubmoduleArithmeticAction p)
theorem leCiSupBddAboveRangeLe_2 (x : MatrixMvPolynomialCondition D.n ℝ) (i) : v.ν (C.θ 3 x i) ≤ dNotMemAdjoin C v x :=
  le_ciSup (f := fun i => v.ν (C.θ 3 x i)) (Finite.bddAbove_range _) i
theorem valuePos_17 (m : x ∈ D.X) : 0 < dNotMemAdjoin C v x ∧ ∃ i, dNotMemAdjoin C v x = v.ν (C.θ 3 x i) := by
  obtain ⟨i, e⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  have : Nonempty _ := ⟨i⟩
  exact ⟨(v.ν.pos e).trans_le (leCiSupBddAboveRangeLe_2 v x i), (exists_eq_ciSup_of_finite).imp fun _ => Eq.symm⟩
theorem algIffMatrix (w : ∀ i, D.subringInProof_4 3 k fun y => C.θ 3 y i) (h3 : 3 ∣ M) :
    SubfieldWittVectorCondition C v M κ f ↔ D.subringInProof_4 M (k * κ) f ∧ ∀ y ∈ D.X, v.ν (f y) ≤ dNotMemAdjoin C v y ^ κ := by
  have e := fun γ (g : γ ∈ D.subMembership M) y m => (funext fun i => (w i).2 γ (subMembershipLePow h3 g) y m :
    C.θ 3 (arithmeticAction γ y) = D.castGt (γ.1.map Int.cast) y ^ k • C.θ 3 y)
  exact ⟨fun h => ⟨⟨h.1, fun γ g y m => by rw [pow_mul]; exact h.2.2 γ g y m _ (e γ g y m)⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2,
    fun γ g y m s q => by rw [h.1.2 γ g y m, pow_mul, smul_left_injective ℂ
      ((C.base 3 three_pos dvd_rfl).1.model.ne y m) (q.symm.trans (e γ g y m))]⟩⟩
theorem evalLeSupport {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {n : ℕ} (h : P.IsHomogeneous n) {z : ι → ℂ} {r : ℝ}
    (b : ∀ i, v.ν (z i) ≤ r) : v.ν (eval z P) ≤ (∑ μ ∈ P.support, v.ν (P.coeff μ)) * r ^ n := by
  rw [eval_eq', Finset.sum_mul]
  refine (v.ν.sum_le _ _).trans (Finset.sum_le_sum fun μ m => ?_)
  rw [map_mul, map_prod, ← (DFunLike.congr_fun Finsupp.degree_eq_weight_one μ).trans (h (mem_support_iff.1 m)),
    Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => v.ν.nonneg _) fun i _ =>
    (map_pow _ _ _).trans_le (pow_le_pow_left₀ (v.ν.nonneg _) (b i) _)) (v.ν.nonneg _)
theorem subMembershipEqRestrict (cn : AutomorphicForms.BasisAevalIdentityCondition) (sl : AdelicGaloisAction.SL) (m : 0 < M) (a : D.subringInProof_4 M k f) : ∃ S : Finset (D.X → ℂ),
    (∀ F, F ∈ S ↔ ∃ γ ∈ D.subMembership 3, F = D.X.restrict (sNeMass k (algebraMapIffMul γ) f)) ∧ D.X.restrict f ∈ S ∧
    ∀ F ∈ S, ∃ F' ∈ D.castGtDet, F = D.X.restrict F' ∧ ∀ γ ∈ D.subMembership 3, D.X.restrict (AutomorphicForms.idealInProof D γ k F') ∈ S := by
  obtain ⟨T, t⟩ := (addIffEqZeroOrPo D 1 M m).1
  have singleMembership : {F | ∃ γ ∈ D.subMembership 3, F = D.X.restrict (sNeMass k (algebraMapIffMul γ) f)}.Finite :=
    (T.finite_toSet.image fun β => D.X.restrict (sNeMass k β f)).subset (by
      rintro _ ⟨γ, g, rfl⟩
      obtain ⟨β, b, δ, c, e⟩ := t _ (subMembershipAddIff g)
      refine ⟨β, b, funext fun x => Eq.trans ?_ (mulIdentity_199 cn a (inv_mem c) (subMembershipAddIff g) x.2)⟩
      rw [e, ← mul_assoc, show algebraMapIffMul δ⁻¹ * algebraMapIffMul δ = 1 from (L.idealIdentityIdentity δ).2, one_mul]
      rfl)
  refine ⟨singleMembership.toFinset, fun F => singleMembership.mem_toFinset, singleMembership.mem_toFinset.2 ⟨1, one_mem _, funext fun x => ?_⟩, fun F h => ?_⟩
  · show f x = sNeMass k (algebraMapIffMul 1) f x
    rw [sNeMass, show algebraMapIffMul (1 : memPts D.n) = 1 from L.idealIdentityEqOne, adjoinIff, singleIdentity_4, AutomorphicForms.P.castGtEqOne cn x.2, one_pow, div_one]
  obtain ⟨γ, g, rfl⟩ := singleMembership.mem_toFinset.1 h
  refine ⟨_, (((sl D _ (subsemiringDep_5 (subMembershipAddIff g))).1 M m).choose_spec.2 k f a).1, rfl, fun δ c => singleMembership.mem_toFinset.2
    ⟨γ * δ, mul_mem g c, funext fun x => ?_⟩⟩
  show sNeMass k (algebraMapIffMul γ) f (arithmeticAction δ x) / D.castGt (δ.1.map Int.cast) x ^ k = _
  rw [← arithmeticActionMulIdentity, castGtIdentity_8 cn (subMembershipAddIff c) x.2, ← castInProof_4, mul_div_cancel_left₀ _ (pow_ne_zero _ (castGtDistinct_2 cn (subMembershipAddIff c) x.2).1), mulIdentity_35]
  rfl
theorem isBoundedAtImInftyGtModularForm (cn : AutomorphicForms.BasisAevalIdentityCondition) (sl : AdelicGaloisAction.SL) (subIsSymm : HeckeWronskians.SubmoduleMvPolynomialCondition_2) (w : mvPolynomialInProof_2.submoduleInProof_3 D 3 (C.θ 3) k) (m : 0 < M) (a : D.subringInProof_4 M (k * κ) f) :
    ∀ᶠ j : ℕ in atTop, ∀ y ∈ D.X, v.ν (f y) ≤ p ^ j * dNotMemAdjoin C v y ^ κ := by
  obtain ⟨S, -, s1, s2⟩ := subMembershipEqRestrict cn sl m a
  obtain ⟨P, p1, -, p2, p3Impl⟩ := subIsSymm D 3 k κ _ _ S w s2
  refine ((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 v.hp.1.one_lt : (1 : ℝ) < p)).eventually_ge_atTop
    (1 + ∑ e ∈ Finset.range P.natDegree, ∑ μ ∈ (P.coeff e).support, v.ν ((P.coeff e).coeff μ))).mono fun j b y h =>
      le_trans ?_ (mul_le_mul_of_nonneg_right b (pow_pos (valuePos_17 v h).1 κ).le)
  have z := (p3Impl ⟨y, h⟩ (f y)).trans (Finset.prod_eq_zero s1 (sub_self _))
  have r := pow_pos (valuePos_17 (C := C) v h).1 κ
  have t : ∀ e, 0 ≤ ∑ μ ∈ (P.coeff e).support, v.ν ((P.coeff e).coeff μ) := fun e => Finset.sum_nonneg fun _ _ => v.ν.nonneg _
  by_contra! c
  have c1 := (le_mul_of_one_le_left r.le (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => t e))).trans_lt c
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_neg_eq] at z
  have u := pow_pos (r.trans c1) P.natDegree
  refine (mul_lt_mul_of_pos_right c u).not_ge (le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) r.le) u.le))
  rw [mul_assoc, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (((map_pow v.ν _ _).symm.trans ((congrArg v.ν z.symm).trans (v.ν.map_neg _))).trans_le
    (v.ν.sum_le _ _)) (v.ν.nonneg _)).trans ((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum fun e q => ?_))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 q)
  have := evalLeSupport v (p2 e) (leCiSupBddAboveRangeLe_2 v y)
  rw [hn, show e + n + 1 - e = n + 1 by omega, pow_mul, pow_succ] at this
  rw [map_mul, map_pow, hn]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (this.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r.le c1.le n) r.le) (t e))) (by positivity)) (v.ν.nonneg _)).trans_eq ?_
  ring

end PureShimura.PowerSeriesExpansions.Q
