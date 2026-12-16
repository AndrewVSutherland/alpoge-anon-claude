import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjointAckConditionCondition3
import P.PureShimuraBounds.AlgebraicPointConditions.DifferentiableOnIdentity
import P.PureShimuraBounds.AlgebraicPointConditions.SubringMvPolynomial
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraBounds.AlgebraicPointConditions.RankCondition

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.NeIffEvalMvPolynomialTheory.AddRightCommCompHasStrictFDerivAtTheory
open PureShimura MvPolynomial K U.idealMvPowerSeries

theorem subMembership_31 : PtsFrameCondition := fun n L J _ J' m M R r θ ζ a => by
  have h := connectedComponentInEqEq L m
  have h2 := isPreconnectedIsPreconnectedEq L m
  obtain ⟨θ', p, q⟩ : ∃ θ', MvPolynomialIsHomogeneousCondition_20 L (hermitianDomain L J') (complexDimension L J') (congruenceSubgroup L J') θ' M R ζ ∧
      rankInProof_3 L (hermitianDomain L J') (complexDimension L J') θ' = rankInProof_3 L (hermitianDomain L J) (complexDimension L J) θ := by
    rw [h, h2, subMembershipIdentity_4 h]
    exact ⟨θ, (modelIffSubMembership_2 L).1 a, rfl⟩
  refine ⟨θ', (modelIffSubMembership_2 L).2 p, fun c k b => ?_⟩
  unfold NumberFieldFinrankCondition_5 FewOptimal CutOutOverField at b ⊢
  rwa [show cone L J' θ' = cone L J θ from q, h, subMembershipIdentity_4 h, closedIdentity_4 h h2, unfoldEqInProof_4 h h2, unfoldEqInProof_5 h h2,
    unfoldUnfoldEqEq h, unfoldUnfoldEqEq_2 h] at b

theorem subringGtMvPolynomial {D : Dt} {M w j : ℕ} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (h : ∀ i, D.subringInProof_4 M w (θ · i)) {P : MvPolynomial κ ℂ}
    (p : P.IsHomogeneous j) : D.subringInProof_4 M (w * j) fun y => eval (θ y) P := ⟨mvPolynomialInProof_2.mvPolynomialMemMinpolyIdentity (fun i => (h i).1) P, fun γ g y u => by
  have e : θ (arithmeticAction γ y) = D.castGt (γ.1.map (Int.cast : ℤ → ℂ)) y ^ w • θ y := funext fun i => (h i).2 γ g y u
  simp only [e, OptimalSubvarieties.mvPolynomialIdentity_2 p, pow_mul]⟩
theorem neIffEval_2 {B κ μ : Type} {Y : Set B} {θ : B → κ → ℂ} {Θ : B → μ → ℂ} {p : B → μ × μ → ℂ} {l : ℕ} (h : IsAlgebraicInlIdentityCondition Y θ Θ)
    (e : ∀ y ∈ Y, ∀ m, p y m = Θ y m.1 * Θ y m.2 ^ l) : IsAlgebraicInlIdentityCondition Y θ p := fun x u => by
  obtain ⟨o, t, d, P, a, b, c⟩ := h x u
  obtain ⟨j, o⟩ := Function.ne_iff.1 o
  have k : ∀ y ∈ Y, ∀ i, eval (p y) (rename (·, j) (P i)) = (Θ y j ^ l) ^ d * eval (Θ y) (P i) := fun y v i => by
    rw [eval_rename, ← OptimalSubvarieties.mvPolynomialIdentity_2 (a i)]
    exact congrArg (eval · _) (funext fun s => (e y v _).trans (mul_comm _ _))
  refine ⟨Function.ne_iff.2 ⟨(j, j), (e x u _).trans_ne (mul_ne_zero o (pow_ne_zero _ o))⟩, t, d, fun i => rename (·, j) (P i),
    fun i => (a i).rename_isHomogeneous, (k x u t).trans_ne (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ o)) b), fun y v =>
      ⟨fun i => ?_, fun n => (c y v).2 (right_ne_zero_of_mul ((k y v t).symm.trans_ne n))⟩⟩
  rw [k y v, k y v, mul_left_comm, (c y v).1 i, mul_left_comm]
variable {R r l : ℕ} {ζ : ℂ}
theorem matrixAlgebraMap_5 {σ : Type} {P : MvPolynomial σ ℤ} (B : ContainsSpecialLinearImpl R) (h : TotalDegreeCondition R P) : matrixInProof_9 R (map (algebraMap ℤ ℂ) P) :=
  ⟨(Finset.sup_mono (support_map_subset _ _)).trans h.1, fun m => coeff_map (algebraMap ℤ ℂ) P m ▸ AckLeAckLtAckRightTheory.subringInProof_14 (h.2 m) (le_trans (by omega) B)⟩
theorem valuationSubringCardGt (B : ContainsSpecialLinearImpl R) {P : MvPolynomial Unit ℤ} (o : P ≠ 0) (h : TotalDegreeCondition R P) (e : aeval (fun _ => ζ) P = 0) : IsAlgebraicSubringCondition (A 2 R) ζ := by
  have := valuationSubringInProof.aevalEqEval (s := cardGt B) (matrixAlgebraMap_5 B h) (Unit × ℂ) (fun a _ => a.2) _
  refine ForAllDataInProof.algebraicIndependentAlgebraic_2.1 Unit ℂ _ (ValInvImpTheory.factorialBound (j := 1) B) (containsSpecialLinearIntermediate B _) (containsSpecialLinearIntermediate B _) () ζ (·.elim)
    (polynomialNotForall (K.P.mono this.h (cardGtMvPolynomial B _ (by decide))) ((eval_map _ _ _).trans e) (not_forall.1 fun k => o ?_)) ()
  exact map_injective (algebraMap ℤ ℂ) Int.cast_injective ((MvPolynomial.funext fun x => (k (x ())).trans (map_zero _).symm).trans (map_zero _).symm)
theorem supportEqUpdate (B : ContainsSpecialLinearImpl R) (c : r ≤ R) (c' : l ≤ R) (z : IsAlgebraicSubringCondition R ζ) {𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ)} (h : ∀ P ∈ 𝓔 ∪ 𝓧, TotalDegreeCondition R P) :
    ElimCardValuationSubringCondition (A 1 R) fun u : Fin r × Fin r → ℂ => ∃ (v : Option (Fin r) → ℂ) (s : ℂ), v none = ζ ∧
      ((∀ P : 𝓔, eval v (map (algebraMap ℤ ℂ) P.1) = 0) ∧ ∃ P : 𝓧, eval v (map (algebraMap ℤ ℂ) P.1) ≠ 0) ∧
        s ≠ 0 ∧ ∀ m, u m = s * (v (some m.1) * v (some m.2) ^ l) := by
  have : mulIdentity (cardGt B) r 0 := ⟨c⟩
  have : mulIdentity (cardGt B) l 0 := ⟨c'⟩
  have : K.CsImpl ℂ (cardGt B) ζ 1 := .subringLinearMap z
  have := fun P : 𝓔 => valuationSubringInProof.aevalEqEval (s := cardGt B) (matrixAlgebraMap_5 B (h P.1 (.inl P.2)))
  have := fun P : 𝓧 => valuationSubringInProof.aevalEqEval (s := cardGt B) (matrixAlgebraMap_5 B (h P.1 (.inr P.2)))
  exact addSubmonoidImp B

theorem fderivIdentity (lv : PureShimura.F.CanonicalHeightsImpl) (fr : mvPolynomialInProof_2.SubringAddSubgroupCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (ch : mvPolynomialInProof_2.BasisDifferentiableCondition) (nu : mvPolynomialInProof_2.PrimrecPrimrecRelCondition_2) (psImpl : mvPolynomialInProof_2.SubMembershipClosedCondition) : IdealValuationSubringCondition := by
  rintro D M k₀ n θ r θ' R ζ M0 - ⟨⟨𝒯, b, one⟩, mvPolynomialInProof, isHomogeneousIdentity, -, full⟩ B hLe_87 minpolyIdentity
  classical
  have le : D.subMembership M ≤ D.subMembership 1 := fun _ u => mvPolynomialInProof_2.subMembershipMembership lv (mvPolynomialInProof_2.subgroupEquiv_2 lv u)
  obtain ⟨d, d0, derivationRatFunc_2, up, totalDegreeIffEval⟩ := mvPolynomialInProof_2.AlgebraicNumbersMatrixIntermediate.subfieldIff lv fr ho le
  obtain ⟨k, k1Impl, hMinpolyIdentityForm, f1, f2⟩ := minpolyIdentity.form
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 mvPolynomialInProof
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 k1Impl
  choose φ p1 p2 using fun i => up _ _ (f1 i)
  obtain ⟨Θ, rfl⟩ : ∃ Θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have hMvPolynomialIdentity_24 : ∀ i, D.subringInProof_4 M (k + 1) (Θ · i) := fun i => ⟨(psImpl D _ le).1 ⟨_, p1 i⟩, (p1 i).2.1⟩
  have f3Impl : ∀ y F, IsFrame D.L D.y₀ y F → Θ y = d F ^ (k + 1) • (θ' · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have finsuppStrictBound := fun y F h => pow_ne_zero (k + 1) (d0 y F h)
  have cn : ∀ W ⊆ D.X, cone D.L D.y₀ θ' W = addSubgroupLam W Θ := fun W hW => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (finsuppStrictBound y F h), by rw [f3Impl y F h, smul_smul, div_mul_cancel₀ _ (finsuppStrictBound y F h)]; exact e⟩,
      fun ⟨y, a, t, t0, e⟩ => (derivationRatFunc_2 y (hW a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (finsuppStrictBound y F h), by rw [e, f3Impl y F h, smul_smul]; rfl⟩⟩
  have mem : ∀ y ∈ D.X, Θ y ∈ cone D.L D.y₀ θ' D.X := fun y u => cn _ le_rfl ▸ ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩
  choose a a1 a2 using fun m : Fin r × Fin r => full (k + 1) _ (mul_comm (k + 1) (l + 1) ▸
    subringGtMvPolynomial hMvPolynomialIdentity_24 (add_comm 1 l ▸ (isHomogeneous_X ℂ m.1).mul (isHomogeneous_X_pow m.2 l)))
  have a3 : ∀ y ∈ D.X, ∀ m, matrixInProof_44 a (θ y) m = Θ y m.1 * Θ y m.2 ^ l := fun y u m => (a2 m y u).symm.trans (by simp)
  have lieLeNorm : IsAlgebraicInlIdentityCondition D.X θ Θ := fun x u => by
    obtain ⟨T, v, o⟩ := b.model.aevalIdentity_3 x u
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T v)
    rw [Finset.prod_singleton] at o
    have : ∀ i, ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (e + 2 * (l + 1)) ∧ Q.IsHomogeneous e ∧ eval (Θ x) Q ≠ 0 ∧
        ∀ y ∈ D.X, θ y t * (θ y i * θ y t ^ (2 * k)) * eval (Θ y) Q = eval (Θ y) P := fun i => by
      have g := subringGtMvPolynomial isHomogeneousIdentity ((isHomogeneous_X ℂ t).mul ((isHomogeneous_X ℂ i).mul (isHomogeneous_X_pow t (2 * k))))
      rw [show (l + 1) * (1 + (1 + 2 * k)) = (k + 1) * (2 * (l + 1)) by ring] at g
      obtain ⟨f, q1Impl, q2Impl⟩ := totalDegreeIffEval _ _ g.1.1 g.2 (mvPolynomialInProof_2.AlgebraicNumbersMatrixIntermediate.differentiableOnIdentity_2 lv ch nu M0 b v (mvPolynomialInProof_2.mvPolynomialMemMinpolyIdentity b.differentiableAtGtTop (X i * X t ^ (2 * k))).2 g.2 fun y => by simp)
      obtain ⟨e, P, Q, s1, s2, s3Impl, s4Impl⟩ := f2 _ f q1Impl _ (mem x u)
      refine ⟨e, P, Q, s1, s2, s3Impl, fun y w => (derivationRatFunc_2 y w).elim fun F h => ?_⟩
      have := d0 y F h
      rw [f3Impl y F h, OptimalSubvarieties.mvPolynomialIdentity_2 s1, OptimalSubvarieties.mvPolynomialIdentity_2 s2, ← s4Impl y F h, q2Impl y F h, pow_add _ e, pow_mul _ (k + 1)]
      simp only [map_mul, map_pow, eval_X]
      field_simp
    choose e P Q s1 s2 s3Impl s4Impl using this
    have q : ∀ y ∈ D.X, ∀ i, eval (Θ y) (P i * ∏ j ∈ Finset.univ.erase i, Q j) =
        θ y t * (θ y i * θ y t ^ (2 * k)) * ∏ j, eval (Θ y) (Q j) := fun y w i => by
      rw [map_mul, map_prod, ← s4Impl i y w, mul_assoc, Finset.mul_prod_erase _ (fun j => eval (Θ y) (Q j)) (Finset.mem_univ i)]
    refine ⟨fun z => minpolyIdentity.ne (z ▸ mem x u), t, ∑ j, e j + 2 * (l + 1), fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j, fun i => ?_,
      (q x u t).trans_ne (mul_ne_zero (mul_ne_zero o (mul_ne_zero o (pow_ne_zero _ o))) (Finset.prod_ne_zero_iff.2 fun j _ => s3Impl j)),
      fun y w => ⟨fun i => ?_, fun z => left_ne_zero_of_mul (left_ne_zero_of_mul ((q y w t).symm.trans_ne z))⟩⟩
    · rw [← Finset.add_sum_erase _ e (Finset.mem_univ i), add_right_comm]
      exact (s1 i).mul (IsHomogeneous.prod _ _ _ fun j _ => s2 j)
    · rw [q y w, q y w]; ring
  refine ⟨Θ, k + 1, a, hMinpolyIdentityForm, ⟨fun y u => cn _ (Set.singleton_subset_iff.2 u), ⟨k1Impl, a1⟩,
    fun y u => ⟨1, one_ne_zero, (funext (a3 y u)).trans (one_smul _ _).symm⟩, lieLeNorm⟩, neIffEval_2 lieLeNorm a3, ?_⟩
  obtain ⟨P₀, z0, z1Impl, z2Impl⟩ := minpolyIdentity.alg
  obtain ⟨𝓔, 𝓧, powMemAddSubmonoid, finCasesExacts⟩ := minpolyIdentity.eqn
  have ev : ∀ (v : Option (Fin r) → ℂ) P, eval v (map (algebraMap ℤ ℂ) P) = aeval v P := fun _ _ => eval_map _ _ _
  have := K.P.eqvAddSubmonoid (supportEqUpdate (l := l) (ValInvImpTheory.factorialBound (j := 2) B) (ValInvImpTheory.powIdentity_2 minpolyIdentity.card) (ValInvImpTheory.powIdentity_2 (by omega)) (valuationSubringCardGt B z0 z1Impl z2Impl) fun P h =>
    ⟨ValInvImpTheory.powIdentity_2 (powMemAddSubmonoid P h).1, fun m => ((powMemAddSubmonoid P h).2 m).trans (Nat.cast_le.2 (ValInvImpTheory.powIdentity_2 le_rfl))⟩) (ValInvImpTheory.addIdentity_4.trans_le (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (k := 9) (by omega)))
  simp only [ev, Subtype.forall, Subtype.exists, exists_prop] at this
  convert this using 2 with u
  constructor
  · rintro ⟨y, w, s, s0, rfl⟩
    exact ⟨fun o => o.elim ζ (Θ y), s, rfl, finCasesExacts.le (mem y w), s0, fun m => congrArg (s * ·) (a3 y w m)⟩
  · rintro ⟨v, s, rfl, h, s0, e⟩
    rw [show v = fun o => o.elim (v none) fun i => v (some i) from funext fun o => by cases o <;> rfl] at h
    obtain ⟨y, w, t, t0, q⟩ := (cn _ le_rfl).le (finCasesExacts.ge h)
    refine ⟨y, w, s * t ^ (l + 1), mul_ne_zero s0 (pow_ne_zero _ t0), funext fun m => ?_⟩
    rw [e, congrFun q m.1, congrFun q m.2, Pi.smul_apply _ (matrixInProof_44 a _), a3 y w]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end PureShimuraBounds.NeIffEvalMvPolynomialTheory.AddRightCommCompHasStrictFDerivAtTheory
