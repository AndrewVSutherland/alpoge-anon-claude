import P.PadicFrobeniusMethod.FrobeniusEigenvalues.GroundNumberFieldCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.MulEqAdd
import P.PadicFrobeniusMethod.WeightSupportedMatrices.GrpLoc
import P.PadicFrobeniusMethod.WeightSupportedMatrices.CoprimeInvEqRightInv

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.hMap_11
open Matrix Dt
open SubgroupZModCondition (subringInProof Eqv isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
variable {p n m N N' M : ℕ} {a b : FlipCondition n (expAevalIdentity p)} {q : primesSubringMonomial p} {r : ℝ}

theorem aevalStrictBound (h : m ≠ 0) : ∀ x : expAevalIdentity p, (∀ q, ‖x q‖ ≤ 1) → ∃ z : ℤ, ∀ q : primesSubringMonomial p, ‖(z : ℚ_[q.1.1]) - x q‖ ≤ ‖(m : ℚ_[q.1.1])‖ := by
  have i : ∀ (z : ℤ) (x : expAevalIdentity p) (q : primesSubringMonomial p), ‖x q‖ ≤ 1 → ‖(z : ℚ_[q.1.1]) - x q‖ ≤ 1 := fun z x q h => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_intCast_le_one _ _) ((norm_neg _).trans_le h))
  induction m using induction_on_primes with
  | zero => exact (h rfl).elim
  | one => exact fun x h => ⟨0, fun q => (i 0 x q (h q)).trans_eq (by rw [Nat.cast_one, norm_one])⟩
  | prime_mul l m hl ih =>
    intro x hx
    have o := fun q : primesSubringMonomial p => K.valuePos_20 q (Nat.pos_of_ne_zero (right_ne_zero_of_mul h))
    obtain ⟨z, hz⟩ := ih (right_ne_zero_of_mul h) x hx
    obtain ⟨y, hy, y1Impl⟩ : ∃ y : expAevalIdentity p, (∀ q, x q = z + m * y q) ∧ ∀ q, ‖y q‖ ≤ 1 := ⟨fun q => (x q - z) / m, fun q => by
      rw [mul_div_cancel₀ _ (norm_pos_iff.1 (o q)), add_sub_cancel], fun q => by
      rw [norm_div, div_le_one (o q), norm_sub_rev]; exact hz q⟩
    obtain ⟨z', hz'⟩ : ∃ z' : ℤ, ∀ q : primesSubringMonomial p, q.1.1 = l → ‖(z' : ℚ_[q.1.1]) - y q‖ ≤ ‖(l : ℚ_[q.1.1])‖ := by
      by_cases c : ∃ q : primesSubringMonomial p, q.1.1 = l
      · obtain ⟨q, rfl⟩ := c
        obtain ⟨z', e⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨y q, y1Impl q⟩ : ℤ_[q.1.1]) (K.valuePos_20 q hl.pos)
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
theorem existsMatrix_14 (h : m ≠ 0) (u : SubfieldCoprimeCondition 1 a 0) : ∃ A : FlipCondition n ℤ, SubfieldCoprimeCondition m (matrixInProof_10 p (isAlgebraicIff A)) a := by
  choose z hz using fun i j => aevalStrictBound h (a i j) fun q => iffMatrixMatrix.1 u q i j
  exact ⟨.of z, fun i j q => (congrArg (fun x => ‖x - a i j q‖) (Rat.cast_intCast _)).trans_le (hz i j q)⟩
theorem expSymIffCastRingHom (hp : p.Prime) {A B : FlipCondition n ℤ} (h : expSym M A B) : SubfieldCoprimeCondition M (matrixInProof_10 p (isAlgebraicIff A)) (matrixInProof_10 p (isAlgebraicIff B)) := by
  choose Z hZImpl using h
  refine matrixInProof_124 hp ⟨0, .of Z, Matrix.ext fun i j => ?_⟩
  simpa [isAlgebraicIff] using congrArg (Int.cast : ℤ → ℚ) (hZImpl i j)
theorem sMODIffPow (h : 0 < N) : PosLinMonLinData q (‖(N : ℚ_[q.1.1])‖ * r) ((N : expAevalIdentity p) • a) ↔ PosLinMonLinData q r a := forall₂_congr fun i j =>
  (iff_of_eq (congrArg (· ≤ _) (norm_mul (N : ℚ_[q.1.1]) (a i j q)))).trans (mul_le_mul_iff_right₀ (K.valuePos_20 q h))
theorem mulPosCastMul (e : a = b) (h : PosLinMonLinData q r b) : PosLinMonLinData q r a := e ▸ h
theorem totalDegreeEqAeval_4 (h : IsUnitMvPolynomialCondition N a) (h' : IsUnitMvPolynomialCondition N' b) : IsUnitMvPolynomialCondition (N * N') (a * b) := ⟨mul_pos h.1 h'.1, h.2.1.mul h'.2.1,
  iffMatrixMatrix.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (iffMatrixMatrix.1 h.2.2.1 q).valuationIdentity_13 (iffMatrixMatrix.1 h'.2.2.1 q),
  iffMatrixMatrix.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm N, Nat.cast_mul, ← smul_mul_smul_comm]; exact (iffMatrixMatrix.1 h'.2.2.2 q).valuationIdentity_13 (iffMatrixMatrix.1 h.2.2.2 q)⟩
abbrev U (n p : ℕ) := (FlipCondition n (expAevalIdentity p))ˣ
def AddSubgroupCondition (N : ℕ) (u : U n p) : Prop := IsUnitMvPolynomialCondition N u.1
variable {g u x y : U n p}
theorem dualNumber_4 : AddSubgroupCondition N u ↔ 0 < N ∧ ∀ q, PosLinMonLinData q 1 ((N : expAevalIdentity p) • u.1) ∧ PosLinMonLinData q 1 ((N : expAevalIdentity p) • u⁻¹.1) := by
  simp only [AddSubgroupCondition, IsUnitMvPolynomialCondition, iffMatrixMatrix, u.isUnit, true_and, coe_units_inv, forall_and]
theorem iffDualNumberOnePos : AddSubgroupCondition 1 u ↔ ∀ q, PosLinMonLinData q 1 u.1 ∧ PosLinMonLinData q 1 u⁻¹.1 := by simp only [dualNumber_4, one_pos, true_and, Nat.cast_one, one_smul]
theorem AddSubgroupCondition.mul (h : AddSubgroupCondition N x) (h' : AddSubgroupCondition N' y) : AddSubgroupCondition (N * N') (x * y) := totalDegreeEqAeval_4 h h'
theorem AddSubgroupCondition.fderivIdentity (h : AddSubgroupCondition N x) : AddSubgroupCondition N x⁻¹ := dualNumber_4.2 ⟨h.1, fun q => ((dualNumber_4.1 h).2 q).symm⟩
theorem AddSubgroupCondition.subringLinearMap (h : AddSubgroupCondition N x) (e : x = y) (e' : N = N' := by ring) : AddSubgroupCondition N' y := e ▸ e' ▸ h
variable (p) in
def aLePow : (FlipCondition n ℚ)ˣ →* U n p := Units.map (subringMonomial p).mapMatrix.toMonoidHom
theorem outIdentity {α : FlipCondition n ℚ} (h : ∃ A, isAlgebraicIff A = (N : ℚ) • α) : PosLinMonLinData q 1 ((N : expAevalIdentity p) • matrixInProof_10 p α) :=
  let ⟨A, e⟩ := h; matrixIdentity_83 (p := p) N α ▸ e ▸ matrixInProof_126 A
theorem aEqZero_5 {α : (FlipCondition n ℚ)ˣ} (h : MvPolynomialIsHomogeneousCondition_2 N α.1) : AddSubgroupCondition N (aLePow p α) := let ⟨a, _, A, B, c, d⟩ := h
  dualNumber_4.2 ⟨a, fun _ => ⟨outIdentity ⟨A, c⟩, outIdentity (α := α⁻¹.1) ⟨B, coe_units_inv α ▸ d⟩⟩⟩
theorem MvPolynomialIsHomogeneousCondition_2.mvPolynomialIdentity {α : FlipCondition n ℚ} (h : MvPolynomialIsHomogeneousCondition_2 N α) : IsUnit α := (isUnit_iff_isUnit_det _).2 h.2.1.isUnit
theorem powPosLeRfl (h : AddSubgroupCondition N g) (c : PosLinMonLinData q ‖((N ^ 2 : ℕ) : ℚ_[q.1.1])‖ (a - b)) (i : PosLinMonLinData q 1 (g⁻¹.1 * b * g.1)) : PosLinMonLinData q 1 (g⁻¹.1 * a * g.1) := by
  refine PosLinMonLinData.subAddCancelMono ((sMODIffPow (pow_pos h.1 2)).1 ?_) le_rfl i
  have := (((dualNumber_4.1 h).2 q).2.mul c one_pos.le (norm_nonneg _)).mul ((dualNumber_4.1 h).2 q).1 (by positivity) one_pos.le
  rwa [one_mul, smul_mul_assoc, smul_mul_smul_comm, ← Nat.cast_mul, ← pow_two, mul_sub, sub_mul] at this
theorem mulOneInvMul (h : AddSubgroupCondition N g) (c : SubfieldCoprimeCondition (N ^ 2) x.1 1) (q) : PosLinMonLinData q 1 (g⁻¹ * x * g).1 :=
  powPosLeRfl h (normIff_2.1 c q) (by rw [mul_one, g.inv_mul]; exact outEqF)
theorem isHomogeneousEqEval (h : AddSubgroupCondition N x) (c : ∀ q : primesSubringMonomial p, PosLinMonLinData q ‖((N * (N * M) : ℕ) : ℚ_[q.1.1])‖ ((N : expAevalIdentity p) • y.1 - (N : expAevalIdentity p) • x.1)) :
    SubfieldCoprimeCondition M (x⁻¹ * y).1 1 := normIff_2.2 fun q => (sMODIffPow h.1).1 ((sMODIffPow h.1).1 (by
  have := ((dualNumber_4.1 h).2 q).2.mul (c q) one_pos.le (norm_nonneg _)
  rwa [one_mul, ← smul_sub, smul_mul_assoc, mul_smul_comm, mul_sub, x.inv_mul, Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul] at this))
theorem exp (hp : p.Prime) (h : ∀ j, AddSubgroupCondition N (u ^ j)) (m0 : 0 < M) : ∃ m, SubfieldCoprimeCondition M (u ^ (m + 1)).1 1 ∧ SubfieldCoprimeCondition M (u ^ (m + 1))⁻¹.1 1 := by
  haveI : NeZero (N * (N * M)) := ⟨(mul_pos (h 0).1 (mul_pos (h 0).1 m0)).ne'⟩
  choose A hA using fun j => existsMatrix_14 (NeZero.ne (N * (N * M))) (h j).2.2.1
  obtain ⟨i, j, ne, c⟩ := Finite.exists_ne_map_eq_of_infinite fun j => (A j).map (Int.cast : ℤ → ZMod (N * (N * M)))
  wlog l : i < j generalizing i j
  · exact this j i ne.symm c.symm (ne.lt_or_gt.resolve_left l)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt l
  have := fun q => ((normIff_2.1 (hA _) q).symm.trans (normIff_2.1 (expSymIffCastRingHom hp fun a b =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ c a b)) q)).trans (normIff_2.1 (hA i) q)
  exact ⟨m, (by group : (u ^ i)⁻¹ * u ^ (i + m + 1) = u ^ (m + 1)) ▸ isHomogeneousEqEval (h i) this,
    (by group : (u ^ (i + m + 1))⁻¹ * u ^ i = (u ^ (m + 1))⁻¹) ▸ isHomogeneousEqEval (h _) fun q => (this q).symm⟩
theorem AddSubgroupCondition.pow (h : AddSubgroupCondition 1 u) (j : ℕ) : AddSubgroupCondition 1 (u ^ j) := AddSubgroupCondition.subringLinearMap (N := 1 ^ j) (x := u ^ j) (IsUnitMvPolynomialCondition.pow h j) rfl (one_pow j)
theorem computableGtPow {G : Type} [Group G] (g u : G) (m : ℕ) : (g⁻¹ * u * g) ^ m = g⁻¹ * u ^ m * g := by
  simpa using conj_pow (i := m) (a := g⁻¹) (b := u)
theorem expPowPos (hp : p.Prime) (h : AddSubgroupCondition N g) (h' : AddSubgroupCondition 1 u) (c : ∀ q, PosLinMonLinData q 1 (g⁻¹ * u * g).1) : AddSubgroupCondition 1 (g⁻¹ * u * g) := iffDualNumberOnePos.2 fun q => ⟨c q, by
  obtain ⟨m, -, e⟩ := exp hp h'.pow (pow_pos h.1 2)
  rw [show (g⁻¹ * u * g)⁻¹ = (g⁻¹ * u * g) ^ m * (g⁻¹ * (u ^ (m + 1))⁻¹ * g) by rw [computableGtPow]; group,
    Units.val_mul, Units.val_pow_eq_pow_val]
  exact ((c q).pow m).valuationIdentity_13 (mulOneInvMul h e q)⟩

theorem zEqOne_2 (elimBound : SubringCountableCondition) (e : Loc p) (h2 : 2 < p) {z : FlipCondition n e.K} (i : e.I z) (s : e.S (z - 1)) (m0 : m ≠ 0) (k : z ^ m = 1) : z = 1 := by
  obtain ⟨Z, rfl⟩ : ∃ Z : FlipCondition n e.W, e.W.subtype.mapMatrix Z = z := ⟨.of fun a b => ⟨_, i a b⟩, rfl⟩
  obtain ⟨⟨-, h, hm⟩, pd, -⟩ := elimBound.2 p e
  rw [← map_one e.W.subtype.mapMatrix] at s k ⊢
  rw [← map_sub] at s
  refine congrArg _ (PureShimura.hMap_11.aevalMemSubmodule_2 e.v.hp.1 h2 pd.1.ne_zero (hm.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))) m0 Z ?_
    (Matrix.map_injective Subtype.val_injective ((map_pow e.W.subtype.mapMatrix Z m).trans k)))
  rw [← map_one (IsLocalRing.residue e.W).mapMatrix, ← sub_eq_zero, ← map_sub]
  refine Matrix.ext fun a b => (IsLocalRing.residue_eq_zero_iff _).2 fun u => ?_
  obtain ⟨y, hy⟩ := u.exists_right_inv
  have := congrArg (fun x : e.W => e.v.ν x.1.1) hy
  simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
  exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) (s a b) ((e.valuationLePow_2 _).1 y.2)).ne this
theorem selGrp_2 (grp : AddSubgroupMatrixCondition) (red : SubmoduleIsHomogeneousCondition) (rat : MvPolynomialAnalyticOnNhdCondition) (elimBound : SubringCountableCondition) : AtTopSubmonoidCondition := fun D C g selImpl => by
  obtain ⟨c1, -, grp⟩ := grp D C g selImpl
  obtain ⟨c2, -, red⟩ := red D C g selImpl
  obtain ⟨c3Impl, -, rat⟩ := rat D C g selImpl
  refine ⟨c1 + c2 + c3Impl + g.s.N * g.s.N + 2, by omega, fun p hp e eg hc P b γ S N bs h => ?_⟩
  have ga := (grp p e eg (by omega)).2.1
  have fr := (red p e eg (by omega)).1
  obtain ⟨-, r1, r2⟩ := rat p e eg (by omega) P b γ bs
  subst eg
  obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
  choose J hJImpl using fun η : S => r2 η (h η η.2).1 (h η η.2).2.1
  have j1Impl := fun η η' => (r1 _ _ (hJImpl η)).1 _ _ (hJImpl η')
  have j2Impl := fun η : S => (r1 _ _ (hJImpl η)).2 (h η η.2).2.2.1
  have hValuationSubringGtPowerSeries : ∀ η η', J (η * η') = J η * J η' := fun η η' => ((r1 _ _ (hJImpl _)).1 _ _ (j1Impl η η').1).2.1 rfl
  let φ : S →* FlipCondition e.s.N e.K := ⟨⟨J, by
    have := (emptyMembership e.hH.1 (j2Impl 1).1).2.1
    rw [← Matrix.mul_one (J 1), ← this, ← Matrix.mul_assoc, ← hValuationSubringGtPowerSeries, one_mul]⟩, hValuationSubringGtPowerSeries⟩
  have o : ∀ η : S, ∃ m, η ^ (m + 1) = 1 := fun η => by
    obtain ⟨u, hu⟩ := (h η η.2).2.2.2.2.1
    have k := fun j => h _ (S.pow_mem η.2 j)
    simp only [← hu, ← Units.val_pow_eq_pow_val] at k
    obtain ⟨m, a, b⟩ := exp hp.out (fun j => (k j).2.2.2) three_pos
    refine ⟨m, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, ← hu, ← Units.val_pow_eq_pow_val]
    exact (fr P ok).2.2.2 _ ⟨ga (k _).1, a, iffMatrixMatrix.2 fun q => coe_units_inv (u ^ (m + 1)) ▸ (normIff_2.1 b q).subAddCancelMono (normLeHouse q 3) outEqF⟩ (k _).2.1
  have i : ∀ η, e.I (φ η) := fun η => ChevalleyGroups.aMembership_3 (e.starIdentity (by omega)) (j2Impl η).1
  obtain ⟨f, hf⟩ := e.idealInclusion e.s.N
  refine (Function.Embedding.encard_le (t := Set.univ) ⟨fun η => ⟨f (φ η), trivial⟩, fun η η' k => ?_⟩).trans ?_
  · obtain ⟨m, hm⟩ := o η
    obtain ⟨m', hm'⟩ := o (η ^ m * η')
    have := zEqOne_2 elimBound e.toLoc (by omega) (i (η ^ m * η')) (by
      rw [← map_one φ, ← hm, pow_succ, map_mul, map_mul, ← Matrix.mul_sub]
      exact .mul (i _) (hf _ _ (i _) (i _) (j2Impl _).2.1 (j2Impl _).2.1 (congrArg Subtype.val k).symm)) m'.succ_ne_zero
      (by rw [← map_pow, hm', map_one])
    replace this : η ^ m * η' = 1 := Subtype.ext ((j1Impl _ 1).2.2 (this.trans (map_one φ).symm))
    exact (show η = η' by rw [← mul_one η, ← this, ← mul_assoc, ← pow_succ', hm, one_mul])
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Nat.cast_pow, Nat.cast_le]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)

end PureShimura.PadicFrobenius.hMap_11
