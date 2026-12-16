import P.PureShimuraBounds.ModelsAndOptimalHeights.MvPolynomialEvalCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.FderivIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.RelIndexSepTheory.CastLeTopUniqueTheory
open PureShimura MvPolynomial SepSmulRightInjectiveTheory NeIffEvalMvPolynomialTheory.AddRightCommCompHasStrictFDerivAtTheory
open NeIffEvalMvPolynomialTheory (addSubgroupLam matrixInProof_44 IsAlgebraicInlIdentityCondition)
open mvPolynomialInProof_2 (matrixInProof_18)
variable {D : Dt} {M k r : ℕ} {θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))}
theorem prodIdentity_5 (wt : mvPolynomialInProof_2.submoduleInProof_3 D M θ k) (i) : matrixInProof_18 D (D.subMembership M) k (θ · i) := fun γ g y v => by
  have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
  rw [Nat.mul_one] at this
  exact this
theorem valuationLePow (lv : PureShimura.F.CanonicalHeightsImpl) (ch : mvPolynomialInProof_2.BasisDifferentiableCondition) (nu : mvPolynomialInProof_2.PrimrecPrimrecRelCondition_2) (M0 : 0 < M) (bs : D.Base M θ 𝒯) (wt : mvPolynomialInProof_2.submoduleInProof_3 D M θ k) {p} (v : {p} ∈ 𝒯) {n : ℕ}
    {f : _ → ℂ} {E : ℝ} (h : ∀ y ∈ D.X, ‖f y‖ ≤ ‖θ y p‖ * (E * ‖θ y‖ ^ n)) : AutomorphicForms.Bd D (k * (n + 1)) f := by
  have : ∀ i, AutomorphicForms.Bd D (k * (n + 1)) fun y => θ y p * θ y i ^ n := fun i => mvPolynomialInProof_2.AlgebraicNumbersMatrixIntermediate.differentiableOnIdentity_2 lv ch nu M0 bs v (mvPolynomialInProof_2.mvPolynomialMemMinpolyIdentity bs.differentiableAtGtTop (X i ^ n)).2
    (fun γ g y v => by have := fun i => prodIdentity_5 wt i γ g y v; simp only [this]; ring) fun y => by simp
  choose c hc using fun i => mvPolynomialInProof_2.valuationLePow_6.1 (this i)
  refine mvPolynomialInProof_2.valuationLePow_6.2 ⟨|E| * ∑ i, |c i|, fun y v => ?_⟩
  have : Nonempty (Fin r) := ⟨p⟩
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖θ y i‖
  refine (mul_le_mul_of_nonneg_right ((h y v).trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self E) (pow_le_pow_left₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) _) (by positivity) (abs_nonneg E)) (norm_nonneg _))) (by positivity)).trans
    (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left ((hc i y v).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))) (abs_nonneg E)))
  rw [norm_mul, norm_pow]
  ring
theorem ackMembership {B ι μ : Type} [Finite ι] {Y : Set B} {ξ : B → ι → ℂ} {Θ : B → μ → ℂ} {N : ℕ} (h : ∀ x ∈ Y, Θ x ≠ 0 ∧ ξ x ≠ 0 ∧ ∃ χ : B → ℂ, χ x ≠ 0 ∧
    ∀ i, ∃ (e : ℕ) (P Q : MvPolynomial μ ℂ), P.IsHomogeneous (e + N) ∧ Q.IsHomogeneous e ∧ eval (Θ x) Q ≠ 0 ∧
      ∀ y ∈ Y, χ y * ξ y i * eval (Θ y) Q = eval (Θ y) P) : IsAlgebraicInlIdentityCondition Y ξ Θ := fun x u => by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨a, b, χ, o, h⟩ := h x u
  obtain ⟨t, b⟩ := Function.ne_iff.1 b
  choose e P Q s1 s2 s3Impl s4Impl using h
  have q : ∀ y ∈ Y, ∀ i, eval (Θ y) (P i * ∏ j ∈ Finset.univ.erase i, Q j) = χ y * ξ y i * ∏ j, eval (Θ y) (Q j) := fun y w i => by
    rw [map_mul, map_prod, ← s4Impl i y w, mul_assoc, Finset.mul_prod_erase _ (fun j => eval (Θ y) (Q j)) (Finset.mem_univ i)]
  refine ⟨a, t, ∑ j, e j + N, fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j, fun i => ?_,
    (q x u t).trans_ne (mul_ne_zero (mul_ne_zero o b) (Finset.prod_ne_zero_iff.2 fun j _ => s3Impl j)),
    fun y w => ⟨fun i => ?_, fun z => right_ne_zero_of_mul (left_ne_zero_of_mul ((q y w t).symm.trans_ne z))⟩⟩
  · rw [← Finset.add_sum_erase _ e (Finset.mem_univ i), add_right_comm]
    exact (s1 i).mul (IsHomogeneous.prod _ _ _ fun j _ => s2 j)
  · rw [q y w, q y w]; ring
theorem matrixFull (lv : PureShimura.F.CanonicalHeightsImpl) (fr : mvPolynomialInProof_2.SubringAddSubgroupCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (ch : mvPolynomialInProof_2.BasisDifferentiableCondition) (nu : mvPolynomialInProof_2.PrimrecPrimrecRelCondition_2) (psImpl : mvPolynomialInProof_2.SubMembershipClosedCondition) : CardSubMembershipCondition_2 := by
  rintro D M k n θ 𝒯 M0 - b wt on Γ lm j m η r θ' s R ζ j0Impl natDegreeBound B matrixInProof_54 ⟨-, hSubringIdentity_5, full⟩ ⟨E, hE⟩ minpolyIdentity
  have le : Γ ≤ D.subMembership 1 := fun _ u => mvPolynomialInProof_2.subMembershipMembership lv (mvPolynomialInProof_2.subgroupEquiv_2 lv (lm u))
  obtain ⟨d, d0, derivationRatFunc_2, up, totalDegreeIffEval⟩ := mvPolynomialInProof_2.AlgebraicNumbersMatrixIntermediate.subfieldIff lv fr ho le
  obtain ⟨k', k1Impl, hLe_87, f1, f2⟩ := minpolyIdentity.form
  obtain ⟨c, hj⟩ := (Nat.dvd_factorial k1Impl hLe_87).trans natDegreeBound
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos wt.1 (Nat.pos_of_mul_pos_left (hj ▸ j0Impl : 0 < k' * c)))
  have e1 : k * j = k' * (l + 1) := by rw [hj, ← hl]; ring
  have lR : l ≤ R := by have := Nat.le_mul_of_pos_left (l + 1) k1Impl; omega
  choose φ p1 p2 using fun i => up _ _ (f1 i)
  obtain ⟨Θ, rfl⟩ : ∃ Θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have hMvPolynomialIdentity_24 : ∀ i, (Θ · i) ∈ mvPolynomialInProof_2.minpolyIdentity D := fun i => (psImpl D _ le).1 ⟨_, p1 i⟩
  have f3Impl : ∀ y F, IsFrame D.L D.y₀ y F → Θ y = d F ^ k' • (θ' · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have finsuppStrictBound := fun y F h => pow_ne_zero k' (d0 y F h)
  have cn : ∀ W ⊆ D.X, cone D.L D.y₀ θ' W = addSubgroupLam W Θ := fun W hW => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (finsuppStrictBound y F h), by rw [f3Impl y F h, smul_smul, div_mul_cancel₀ _ (finsuppStrictBound y F h)]; exact e⟩,
      fun ⟨y, a, t, t0, e⟩ => (derivationRatFunc_2 y (hW a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (finsuppStrictBound y F h), by rw [e, f3Impl y F h, smul_smul]; rfl⟩⟩
  have mem : ∀ y ∈ D.X, Θ y ∈ cone D.L D.y₀ θ' D.X := fun y u => cn _ le_rfl ▸ ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩
  choose α a2 using fun m : Fin r × Fin r => full (fun y => Θ y m.1 * Θ y m.2 ^ l) (mul_mem (hMvPolynomialIdentity_24 m.1) (pow_mem (hMvPolynomialIdentity_24 m.2) l) :) fun γ g y v => by
    have := fun i => (p1 i).2.1 γ g y v
    simp only [this, e1]; ring
  obtain ⟨a, a1, a3⟩ : ∃ a : Fin r × Fin r → MvPolynomial (Fin m) ℂ, (∀ m, (a m).IsHomogeneous 1) ∧
      ∀ y ∈ D.X, ∀ m, matrixInProof_44 a (η y) m = Θ y m.1 * Θ y m.2 ^ l := ⟨fun m => ∑ i, C (α m i) * X i,
    fun m => IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _, fun y u m => Eq.trans (by simp [matrixInProof_44, dotProduct]) (a2 m y u).symm⟩
  have polynomialMvPolynomial : ∀ i, (θ · i) ∈ mvPolynomialInProof_2.minpolyIdentity D := b.differentiableAtGtTop
  have lieLeNorm : ∀ (ι : Type) [Finite ι] (ξ : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ) (w : ℕ) (E : ℝ), w < 3 * j → (∀ i, (ξ · i) ∈ mvPolynomialInProof_2.differentiableAtGtTop D ∧ matrixInProof_18 D Γ (k * w) (ξ · i)) →
      (∀ y ∈ D.X, (∀ i, ‖ξ y i‖ ≤ E * ‖θ y‖ ^ w) ∧ ∀ p, {p} ∈ 𝒯 → ξ y = 0 → θ y p = 0) → IsAlgebraicInlIdentityCondition D.X ξ Θ := fun ι _ ξ w E lt h h' =>
    ackMembership (N := 3 * (l + 1)) fun x u => by
      obtain ⟨T, v, o⟩ := b.model.aevalIdentity_3 x u
      obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (on T v)
      rw [Finset.prod_singleton] at o
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt lt
      refine ⟨fun z => minpolyIdentity.ne (z ▸ mem x u), mt ((h' x u).2 t v) o, fun y => θ y t ^ (z + 1), pow_ne_zero _ o, fun i => ?_⟩
      obtain ⟨f, q1Impl, q2Impl⟩ := totalDegreeIffEval (fun y => θ y t ^ (z + 1) * ξ y i) (k * (w + z + 1)) (mul_mem (pow_mem (polynomialMvPolynomial t).1 _) (h i).1 : _ ∈ mvPolynomialInProof_2.differentiableAtGtTop D)
        (fun γ g y v => by have := prodIdentity_5 wt t γ (lm g) y v; have := (h i).2 γ g y v; simp only [*]; ring) (valuationLePow lv ch nu M0 b wt v (E := E) fun y v => by
          rw [norm_mul, norm_pow, pow_succ', mul_assoc, pow_add, ← mul_assoc E, mul_comm (E * _)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ t) _) ((h' y v).1 i) (norm_nonneg _)
            (by positivity)) (norm_nonneg _))
      rw [show k * (w + z + 1) = k' * (3 * (l + 1)) by rw [← hz, mul_left_comm, e1, mul_left_comm]] at q1Impl q2Impl
      obtain ⟨e, P, Q, s1, s2, s3Impl, s4Impl⟩ := f2 _ f q1Impl _ (mem x u)
      refine ⟨e, P, Q, s1, s2, s3Impl, fun y w => (derivationRatFunc_2 y w).elim fun F h => ?_⟩
      have := d0 y F h
      rw [f3Impl y F h, OptimalSubvarieties.mvPolynomialIdentity_2 s1, OptimalSubvarieties.mvPolynomialIdentity_2 s2, ← s4Impl y F h, q2Impl y F h, pow_add _ e, pow_mul _ k']
      field_simp
  have i1Impl := lieLeNorm _ η j E (by omega) (fun i => ⟨(hSubringIdentity_5 i).1.1, (hSubringIdentity_5 i).2⟩) fun y u => ⟨fun i => (norm_le_pi_norm _ i).trans (hE y u), fun p _ z => by
    obtain ⟨c, h⟩ := full (fun y => θ y p ^ j) (pow_mem (polynomialMvPolynomial p) j :) fun γ g y v => by
      have := prodIdentity_5 wt p γ (lm g) y v
      simp only [this]; ring
    exact pow_eq_zero_iff j0Impl.ne' |>.1 ((h y u).trans (z ▸ dotProduct_zero c))⟩
  refine ⟨Θ, l, a, lR, ⟨fun y u => cn _ (Set.singleton_subset_iff.2 u), ⟨one_pos, a1⟩,
    fun y u => ⟨1, one_ne_zero, (funext (a3 y u)).trans (one_smul _ _).symm⟩, i1Impl⟩, neIffEval_2 i1Impl a3, ?_, lieLeNorm _ _ 2 1 (by omega) ?_ fun y u => ⟨?_, fun p v z =>
      mul_self_eq_zero.1 ((congrArg (· * θ y p) (pow_one _).symm).trans (congrFun z (⟨p, v⟩, .inl p)))⟩⟩
  rotate_left
  · rintro ⟨p, i | ⟨_, ⟨⟩⟩⟩
    refine ⟨(mul_mem (pow_mem (polynomialMvPolynomial p).1 1) (polynomialMvPolynomial i).1 : _ ∈ mvPolynomialInProof_2.differentiableAtGtTop D), fun γ g y v => ?_⟩
    have := fun i => prodIdentity_5 wt i γ (lm g) y v
    simp only [toSubmoduleInProof, Sum.elim_inl, this]; ring
  · rintro ⟨p, i | ⟨_, ⟨⟩⟩⟩
    show ‖θ y p ^ 1 * θ y i‖ ≤ _
    rw [norm_mul, pow_one, one_mul, sq]
    gcongr <;> exact norm_le_pi_norm _ _
  obtain ⟨P₀, z0, z1Impl, z2Impl⟩ := minpolyIdentity.alg
  obtain ⟨𝓔, 𝓧, powMemAddSubmonoid, finCasesExacts⟩ := minpolyIdentity.eqn
  replace matrixInProof_54 : s ≤ R := by omega
  have ev : ∀ (v : Option (Fin r) → ℂ) P, eval v (map (algebraMap ℤ ℂ) P) = aeval v P := fun _ _ => eval_map _ _ _
  have := K.P.eqvAddSubmonoid (supportEqUpdate (l := l) (ValInvImpTheory.factorialBound (j := 2) B) (ValInvImpTheory.powIdentity_2 (minpolyIdentity.card.trans matrixInProof_54)) (ValInvImpTheory.powIdentity_2 lR)
    (valuationSubringCardGt B z0 ⟨z1Impl.1.trans matrixInProof_54, fun m => (z1Impl.2 m).trans (Nat.cast_le.2 matrixInProof_54)⟩ z2Impl) fun P h =>
    ⟨ValInvImpTheory.powIdentity_2 ((powMemAddSubmonoid P h).1.trans matrixInProof_54), fun m => ((powMemAddSubmonoid P h).2 m).trans (Nat.cast_le.2 (ValInvImpTheory.powIdentity_2 matrixInProof_54))⟩) (ValInvImpTheory.addIdentity_4.trans_le (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (k := 9) (by omega)))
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
end PureShimuraBounds.RelIndexSepTheory.CastLeTopUniqueTheory
