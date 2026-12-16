import P.SpecialClosureComplexity.AuxiliaryModularForms.MemSubtypeFinSigmaFinEquiv
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.CardCondition
import P.SpecialClosureComplexity.AuxiliaryModularForms.QuotientGroupOutEq
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealL

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AuxiliaryModularForms.E1Impl
open Matrix PureShimura.Z.subringInProof PureShimura.IsAlgebraicSubringCondition_2 PureShimura.IsAlgebraicSubringCondition_2.Q PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition PureShimura.GaloisActionOnPoints.K subalgebraInProof_4
open SubgroupZModCondition (subringInProof ValuationLamCondition isAlgebraicIff)
open W (aevalIff_2 CardCondition)
open SpecialClosureComplexity (AtTopHQCondition LogCardCondition_3 EncArrTopEncData)
open AutomorphicForms (BasisAevalIdentityCondition)
open AutomorphicForms.P (subalgebraInProof_6 arithmeticActionIdentity arithmeticActionEqEval)
open GaloisActionOnPoints (idealInProof)
variable {D : Dt}

theorem oneIdentity_214 (D : Dt) : ∃ Z : ℕ, ∀ γ ∈ D.subMembership 3, Z * InvariantKernel.instValuationSubringMax D D.y₀ (arithmeticAction γ D.y₀ - D.y₀) < 1 → γ = 1 := by
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨C, C0, h⟩ := AutomorphicForms.P.existsArithmeticActionSqrtBound (D := D) L.lieInProof_3
  obtain ⟨T, hT⟩ := exists_nat_ge (C * ((1 + ‖D.y₀‖) * (1 + (1 + ‖D.y₀‖))))
  have fin : {A : FlipCondition D.n ℤ | ∀ i, A i ∈ {a : Fin D.n → ℤ | ∀ j, a j ∈ Set.Icc (-T : ℤ) T}}.Finite :=
    .pi' fun _ => .pi' fun _ => Set.finite_Icc _ _
  obtain ⟨c, c0, hc⟩ := ((isCompact_sphere 0 1).union ((fin.image fun A => A.map (Int.cast : ℤ → ℝ) *ᵥ D.y₀ - D.y₀).diff
    (t := {0})).isCompact).exists_forall_le' (f := InvariantKernel.instValuationSubringMax D D.y₀) (a := 0)
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn fun v m =>
      (L.matrixPosDef D.mem).dotProduct_mulVec_pos (m.elim (fun a z => by simp [z] at a) (·.2))
  obtain ⟨Z, hZImpl⟩ := exists_nat_ge c⁻¹
  refine ⟨Z, fun γ g l => by_contra fun n => l.not_ge (le_trans ?_ (mul_le_mul hZImpl (?_ : c ≤ _) c0.le Z.cast_nonneg))⟩
  · exact (inv_mul_cancel₀ c0.ne').ge
  obtain l | l := le_total ‖arithmeticAction γ D.y₀ - D.y₀‖ 1
  · refine hc _ (.inr ⟨⟨γ.1, fun i j => abs_le.1 (Int.cast_le (R := ℝ).1 ?_), rfl⟩, fun z =>
      n (invMulEqOneSubtypeEq g (one_mem _) y0Impl ((sub_eq_zero.1 z).trans (arithmeticActionEqEval _).symm))⟩)
    rw [Int.cast_abs, Int.cast_natCast]
    refine (h γ (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg g) _ y0Impl i j).trans (le_trans ?_ hT)
    have := norm_le_norm_sub_add (arithmeticAction γ D.y₀) D.y₀
    gcongr; linarith
  generalize arithmeticAction γ D.y₀ - D.y₀ = v at l
  have v0 : ‖v‖ ≠ 0 := (one_pos.trans_le l).ne'
  have := hc (‖v‖⁻¹ • v) (.inl (by simp [norm_smul, v0]))
  rw [← smul_inv_smul₀ v0 v, InvariantKernel.instValuationSubringMax, mulVec_smul, smul_dotProduct, dotProduct_smul]
  exact this.trans (le_trans (le_mul_of_one_le_left (c0.le.trans this) l) (le_mul_of_one_le_left
    (mul_nonneg (norm_nonneg _) (c0.le.trans this)) l))
theorem ringHomBound (cn : BasisAevalIdentityCondition) (D : Dt) : ∃ Z : ℕ, ∀ Γ N, SpecialClosureComplexity.MatrixZModCondition D Γ N → ∃ Ξ : Finset _, Γ.relIndex (D.subMembership 3) ≤ Ξ.card ∧ AtTopHQCondition D Γ Z Ξ := by
  classical
  refine (oneIdentity_214 D).imp fun Z h Γ N l => ?_
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨Q, _, r, r1, r2, addBound⟩ := effectiveFaltingsIffRoot l.1 l.2.2.1 (le_refl (D.subMembership 3))
  refine ⟨Finset.univ.image fun q => arithmeticAction (r q) D.y₀, ?_, fun y m => ?_⟩
  · rw [Finset.card_image_of_injective _ fun q q' e => addBound q q' (by
      rw [invMulEqOneSubtypeEq (r1 q) (r1 q') y0Impl e, mul_inv_cancel]; exact one_mem _), Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective (fun q => QuotientGroup.mk ⟨_, inv_mem (r1 q)⟩) (QuotientGroup.forall_mk.2 fun γ =>
      (r2 _ (inv_mem γ.2)).imp fun q a => (QuotientGroup.eq.2 a).symm)
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 m
  refine ⟨addSubgroupMembership (r1 q) y0Impl, fun y' m' γ g o => ?_⟩
  obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 m'
  have e := h _ (mul_mem (inv_mem (r1 q)) (mul_mem (l.2.2.2 g) (r1 q'))) (lt_of_eq_of_lt (congrArg _
    (((InvariantKernel.A.mulNonsingInvAddBound (idealIdentity_7 cn (r1 q))).instValuationSubringMax (a' := D.y₀) (m' := D.mem) _ _).symm.trans (congrArg _ ((mulVec_sub _ _ _).trans
      (congrArg (· - _) ((arithmeticActionIdentity _ _ _).symm.trans (by rw [mul_inv_cancel_left, arithmeticActionIdentity]))))))) o)
  rw [inv_mul_eq_one] at e
  obtain rfl := addBound q q' (by rwa [e, mul_inv_cancel_right])
  exact ⟨right_eq_mul.1 e, rfl⟩
set_option maxHeartbeats 800000 in
theorem isSaturatedComapDistinct (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (addBound_3 : F.LieSubmoduleCondition) (cls : SubringNumberFieldCondition) {p j : ℕ} (E : ℕ) (pp : p.Prime) (c : Nat.Coprime 3 p) {G}
    (g : D.subringInProof_4 3 j G) (n : ∃ y ∈ D.X, G y ≠ 0) : ∃ m ≤ E ^ (2 * D.n ^ 2), ∃ f, D.subringInProof_4 3 (j * m) f ∧ (∃ y ∈ D.X, f y ≠ 0) ∧
      ∀ a ∈ submoduleResidueField D p E 3, ∀ y ∈ D.X, G (aevalIff_2 a y) = 0 → f y = 0 := by
  classical
  obtain ⟨ch, -⟩ := addBound_2 D
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨t, ⟨t1, t2, t3Impl⟩, aevalEqZero⟩ := exists_minimalFor_of_wellFoundedLT _ Finset.card (cls D p E 3 pp c).2
  have un : ∀ a ∈ t, ∀ b ∈ t, ∀ γ ∈ D.subMembership 3, a = isAlgebraicIff γ.1 * b → a = b := fun a u b v γ w e => by_contra fun n =>
    (Finset.card_erase_lt_of_mem u).not_ge (aevalEqZero ⟨Finset.card_erase_le.trans t1, fun _ m => t2 (Finset.mem_of_mem_erase m),
      fun g m => by
        obtain ⟨δ, d, g₀, m₀, rfl⟩ := t3Impl g m
        obtain rfl | o := eq_or_ne g₀ a
        · exact ⟨δ * γ, mul_mem d w, b, Finset.mem_erase.2 ⟨Ne.symm n, v⟩, by rw [mulIdentity_7, mul_assoc, ← e]⟩
        · exact ⟨δ, d, g₀, Finset.mem_erase.2 ⟨o, m₀⟩, rfl⟩⟩ Finset.card_erase_le)
  have aevalMemSubmodule := fun a : t => comapIdentity_6 (subsemiringDep_11 (t2 a.2))
  have minpolyIdentity : ∀ s : Finset t, ∏ a ∈ s, idealInProof D (matrixInProof_4 a.1) j G ∈ subalgebraInProof_6 D := fun s =>
    prod_mem fun a _ => idealMembership_4 cn L.lieInProof_3 L.lieInProof_6 ch (aevalMemSubmodule a) g.1
  refine ⟨t.card, t1, ∏ a : t, idealInProof D (matrixInProof_4 a.1) j G, ⟨minpolyIdentity _, fun γ w y m => ?_⟩, ?_, fun a' u' y m z => ?_⟩
  · choose δ d π q e using fun a : t => t3Impl _ (mulIdentity_226 (one_mem _) w ((one_mul γ).symm ▸ w) (t2 a.2))
    simp only [show algebraMapIffMul (1 : memPts D.n) = 1 from map_one (idealEqTop _), one_mul] at e
    rw [Finset.prod_apply, Finset.prod_apply, pow_mul, ← Fintype.card_coe, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Fintype.prod_bijective (fun a : t => (⟨π a, q a⟩ : t)) (Finite.injective_iff_bijective.1 fun a b o => Subtype.ext
      (un _ a.2 _ b.2 _ (mul_mem (d a) (inv_mem (d b))) ?_)) _ _ fun a => idealEqCastGt_2 cn (aevalMemSubmodule a) (aevalMemSubmodule ⟨_, q a⟩) w (by
        rw [← matrixEqArithmeticAction, ← matrixEqArithmeticAction, ← L.mulIdentity_4, ← L.mulIdentity_4]; exact congrArg matrixInProof_4 (e a)) (g.2 _ (d a)) m
    rw [← mul_one a.1, ← mul_one b.1, ← mulEqOne_14 γ, ← mul_assoc, ← mul_assoc b.1, e, e, show π a = π b from congrArg Subtype.val o,
      mulIdentity_7, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (isAlgebraicIff (δ b)⁻¹.1), invEqRightInvSubMembershipEq, one_mul]
  · have ir := (addBound_3 D ⊤ D.y₀ ⟨y0Impl, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩).2.2.2.2.2.2.2.1
    induction (Finset.univ : Finset t) using Finset.induction_on with
    | empty => exact ⟨_, y0Impl, one_ne_zero⟩
    | insert a s o ih =>
      by_contra! z
      obtain ⟨b, m', n⟩ := n
      obtain ⟨y, m, rfl⟩ := (L.bijectiveSubsetMatrix (subsemiringDep_11 (t2 a.2))).2 m'
      exact (ir _ _ (idealMembership_4 cn L.lieInProof_3 L.lieInProof_6 ch (aevalMemSubmodule a) g.1).1 (minpolyIdentity s).1 fun y m =>
        (congrFun (Finset.prod_insert o) y).symm.trans (z y m.1)).elim (fun u => n ((mulNeZero_3 cn (aevalMemSubmodule a) m).1 (u y ⟨m, L.yMemSubmodule⟩)))
        fun u => ih.elim fun y v => v.2 (u y ⟨v.1, L.yMemSubmodule⟩)
  obtain ⟨δ, d, a, u, rfl⟩ := t3Impl a' u'
  have := g.2 δ⁻¹ (inv_mem d) (arithmeticAction δ (aevalIff_2 a y)) (addSubgroupMembership d ((t2 u).1.2 y m))
  rw [aevalIffIdentity, aevalIffEqArithmeticAction_2] at z
  rw [AdelicGaloisAction.arithmeticActionIdentity_2, z, mul_zero] at this
  rw [Finset.prod_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨a, u⟩ : t)) ((mulNeZero_3 (f := G) (k := j) cn (aevalMemSubmodule ⟨a, u⟩) m).2 this)
theorem prodIdentity_3 {X : ℝ} {A M E b n : ℕ} (h : 2 ≤ X) (hA : Real.log A ≤ X) (hM : Real.log M ≤ X) (hE : (E : ℝ) ≤ X)
    (l : n ≤ A * M ^ b + A * E ^ b) : Real.log (1 + n) ≤ (b + 2) * X := by
  have e := Real.add_one_le_exp X
  have a1 := Real.le_exp_of_log_le hA
  have a2 := Real.le_exp_of_log_le hM
  have a3 : (E : ℝ) ≤ Real.exp X := by linarith
  have a4Impl : (n : ℝ) ≤ Real.exp X * Real.exp X ^ b + Real.exp X * Real.exp X ^ b := (Nat.cast_le.2 l).trans (by push_cast; gcongr)
  have ackBound_2 := one_le_mul_of_one_le_of_one_le (show 1 ≤ Real.exp X by linarith) (one_le_pow₀ (show 1 ≤ Real.exp X by linarith) (n := b))
  rw [Real.log_le_iff_le_exp (by positivity), add_mul, Real.exp_add, Real.exp_nat_mul, two_mul, Real.exp_add]
  nlinarith
def mvPolynomialPowerSeries {R : Type} [CommSemiring R] (c : ℕ) (U : R) : R :=
  U * (4 * U ^ 2 * U + (U * ((4 * U ^ 2) ^ c + 4 * U ^ 2 * (3 * U)) + 4 * U ^ 2 * U)) * U
theorem logBound_20 {U n k' w₁ w₂ J T r : ℝ} {c : ℕ} (U2Impl : 2 ≤ U) (J0Impl : 0 < J) (mvPolynomialInProof : 0 ≤ k') (a1 : 0 ≤ w₁) (a2 : 0 ≤ w₂) (powerSeries : 0 ≤ T)
    (tendstoGtAtTop : 0 ≤ r) (hn : n ≤ U) (hk : k' ≤ J * (4 * U ^ 2)) (h1 : w₁ ≤ U) (h2 : w₂ ≤ U) (hT : T ≤ U) (hr : r ≤ U) :
    n * (k' * w₂ + (w₁ * (J * (4 * U ^ 2) ^ c + k' * (U + 2 * r)) + k' * U)) * T < J * (⌊mvPolynomialPowerSeries c U⌋₊ + 1) :=
  calc _ ≤ U * (J * (4 * U ^ 2) * U + (U * (J * (4 * U ^ 2) ^ c + J * (4 * U ^ 2) * (U + 2 * U)) + J * (4 * U ^ 2) * U)) * U := by
        gcongr
    _ = J * mvPolynomialPowerSeries c U := by rw [mvPolynomialPowerSeries]; ring
    _ < _ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) J0Impl

set_option maxHeartbeats 1000000 in
theorem auxCls (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (addBound_3 : F.LieSubmoduleCondition) (S : EvenAevalIdentityValuationData) : SubgroupCondition_8 S := by
  intro mvPolynomialAddBound aux addIdentityMatrix compContinuousWithinAt_2 pl lp cls derivationMvPolynomial _ D₀ D ι _ cr
  classical
  by_cases al : AlgImpl (S.C D₀)
  swap
  · exact ⟨0, fun X _ _ _ _ _ x _ _ _ _ _ _ _ _ pxImpl => (al ⟨x, (pxImpl x (.inl rfl)).1.1, X,
      cardCondition_12 (pxImpl x (.inl rfl)).1.1 (pxImpl x (.inl rfl)).2⟩).elim⟩
  obtain ⟨⟨c₁, mvPolynomialAddBound⟩, ⟨c₂, aux⟩, ⟨c₃, lp⟩, Z, fb⟩ := And.intro (mvPolynomialAddBound D₀ cr al D.n) (And.intro (aux D.n) (And.intro (lp D₀ cr) (ringHomBound cn D)))
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨hAuxInProof_5, -⟩, -⟩, -⟩ := cr
  obtain ⟨b, hb⟩ : ∃ b, b = 3 * D₀.n ^ 2 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (b + 3 + 1) * (c₁ + c₃ + Z + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := A.mNePolynomial ((4 * .X ^ 2 + .X + (2 * (mvPolynomialPowerSeries c₂ .X + 1) + 1)) ^ c₂)
  obtain ⟨e', heImpl⟩ := A.mNePolynomial ((4 * (.X ^ κ) ^ 2 * .X) ^ c₂ * .X ^ (2 * D.n ^ 2))
  simp only [mvPolynomialPowerSeries, map_pow, map_add, map_mul, map_one, map_ofNat, Polynomial.aeval_X] at he heImpl
  refine ⟨κ * e + e', fun X Γ N M A k x y p v E d s0 lamIdentity _ pt _ hX cp st _ differentiableOnIdentity factorialBound => ?_⟩
  obtain ⟨A', s0, i0, sub⟩ : ∃ A', LogCardCondition_3 Γ M A' D.n X ∧ ι ∈ A' ∧ A ⊆ A' := ⟨_, s0, Finset.mem_insert_self _ _, Finset.subset_insert _ _⟩
  obtain ⟨sD, totalDegreeIffEval, lv, logLeSubmodule, valueEqZero_22, submoduleSubfield_3, ι', Y₀, hSubmoduleSubfieldNatural, naturalInProof_2, hA⟩ := id s0
  obtain ⟨⟨pxImpl, hx⟩, pyImpl, hy⟩ := And.intro (pt x (.inl rfl)) (pt y (.inr rfl))
  have iffSubringSubMembership : subringInProof p (M ^ 3) := ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), cp.pow_left 3⟩
  have subalgebraInProof_4 := ePosInProof_2 st
  have vIdentity_4 : (Module.finrank ℚ k + E : ℝ) ≤ X := (le_add_of_nonneg_right p.cast_nonneg).trans hX
  have SubmonoidSubmoduleCondition : (E : ℝ) ≤ X := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans vIdentity_4
  obtain ⟨-, s₁, n₁, m₁, e₁⟩ := cls D₀ p E _ v.hp.1 iffSubringSubMembership.2.2
  obtain ⟨Q, _, r, r1, r2, addBound⟩ := effectiveFaltingsIffRoot iffSubringSubMembership.1 (le_refl (D₀.subMembership (M ^ 3))) (le_refl (D₀.subMembership 3))
  have countableAlgebraicNumbers : Fintype.card Q ≤ M ^ b := by
    haveI : NeZero (M ^ 3) := ⟨iffSubringSubMembership.1.ne'⟩
    refine (Fintype.card_le_of_injective (fun q => (r q).1.map (Int.cast : ℤ → ZMod (M ^ 3))) fun q q' o => addBound q q'
      ((subMembershipIff (r1 q) (r1 q')).2 (AdelicGaloisAction.expSymIffCastRingHom.2 o))).trans_eq ?_
    exact (show _ = ((M ^ 3) ^ D₀.n) ^ D₀.n from Fintype.card_fun.trans (by simp)).trans (by rw [hb, ← pow_mul, ← pow_mul, sq])
  have injectiveNeSubmatrix : 1 ≤ X := one_le_two.trans logLeSubmodule
  have mvPolynomialEqDet : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (b + 3 : ℕ) * X + 2 → j ≤ c₁ + c₃ + Z + 1 → t ^ j ≤ X ^ κ := fun t j t0 l l' => by
    rw [hκ, pow_mul]
    exact (pow_le_pow_left₀ t0 (l.trans (by
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_right (uniformPoints_5 logLeSubmodule (b + 3)) (zero_le_one.trans injectiveNeSubmatrix)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ injectiveNeSubmatrix) l')
  replace factorialBound := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ injectiveNeSubmatrix (Nat.le_add_right _ e')) d.cast_nonneg).trans_lt factorialBound
  have UW : X ^ κ ≤ (N + X) ^ κ := pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_left N.cast_nonneg) κ
  rw [pow_mul] at factorialBound
  generalize X ^ κ = U at factorialBound mvPolynomialEqDet UW
  push_cast at mvPolynomialEqDet
  have mvPolynomialBound_3 : 0 ≤ b * X := by positivity
  have ratFunc_23 : X ≤ U := (pow_one X).symm.trans_le (mvPolynomialEqDet X 1 (by linarith) (by linarith) (by omega))
  have mvPolynomialInProof_380 : (Z : ℝ) ≤ U := le_trans (by exact_mod_cast Z.lt_two_pow_self.le) (mvPolynomialEqDet 2 Z zero_le_two (by linarith) (by omega))
  have U2Impl := logLeSubmodule.trans ratFunc_23
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨ρ, w, z, em, logDetEqMax, ch, w₁, w₂, lw, pb⟩ := mvPolynomialAddBound D ι' Y₀ sD totalDegreeIffEval hSubmoduleSubfieldNatural
  have instIsUltrametricDistMatrix : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (mvPolynomialEqDet (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have submoduleInProof_160 := instIsUltrametricDistMatrix ρ (le_add_self.trans em.pos.2.2.2.2)
  have hLeAddSelfIdentity_2 := instIsUltrametricDistMatrix w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A', PbImpl ((S.C D₀).θ 3) z α w₁ w₂ U := fun α i => by
    obtain ⟨p1, p2, p3Impl, -, f, primrecGtPair, primrecGt, mulVecAddMulVecSmul⟩ := pb _ _ (hA α i).1 (hA α i).2.1 lv.1
    have := Real.log_natCast_nonneg M
    exact ⟨p1, p2, p3Impl, by linarith, f, primrecGtPair, primrecGt, fun i => generalPositionDominates (mulVecAddMulVecSmul i) (mvPolynomialEqDet _ _ (by positivity) (by linarith) (by omega))
      fun _ _ => rfl⟩
  obtain ⟨P₀, hP, countablePolynomial⟩ : ∃ P₀ : Finset _, (∀ b, b ∈ P₀ ↔ ∃ α ∈ A', ∃ q, aevalIff_2 α (arithmeticAction (r q) x) = b) ∧ P₀.card ≤ A'.card * M ^ b :=
    ⟨Finset.image₂ (fun α q => aevalIff_2 α (arithmeticAction (r q) x)) A' Finset.univ, fun b => by simp,
      (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ countableAlgebraicNumbers)⟩
  obtain ⟨P₁, hP', hCommIdentity⟩ : ∃ P₁ : Finset _, (∀ b, b ∈ P₁ ↔ ∃ α ∈ A', ∃ g ∈ s₁, aevalIff_2 α (aevalIff_2 g y) = b) ∧ P₁.card ≤ A'.card * E ^ b :=
    ⟨Finset.image₂ (fun α g => aevalIff_2 α (aevalIff_2 g y)) A' s₁, fun b => Finset.mem_image₂, (Finset.card_image₂_le _ _ _).trans
      (Nat.mul_le_mul_left _ (n₁.trans (Nat.pow_le_pow_right subalgebraInProof_4 (by omega))))⟩
  have hUnionEqMemUnion : ↑(P₀ ∪ P₁) ⊆ D.X := fun b m => (Finset.mem_union.1 m).elim
    (fun m => let ⟨α, i, q, e⟩ := (hP b).1 m; e ▸ (pb α i).1.2 _ (addSubgroupMembership (r1 q) pxImpl.1))
    fun m => let ⟨α, i, _, q, e⟩ := (hP' b).1 m; e ▸ (pb α i).1.2 _ ((m₁ q).1.2 _ pyImpl.1)
  have hProdIdentityIdentity := prodIdentity_3 logLeSubmodule submoduleSubfield_3 valueEqZero_22 SubmonoidSubmoduleCondition ((Finset.card_union_le _ _).trans (add_le_add countablePolynomial hCommIdentity))
  obtain ⟨s, 𝔇, β, h, cs, wr⟩ := ch _ hUnionEqMemUnion
  have analyticAtInProof : 0 ≤ Real.log (1 + (P₀ ∪ P₁).card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  replace cs := etaleCoordinates_3 cs (mvPolynomialEqDet _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := cardCondition_13 cs
  have hp : ∀ b ∈ P₀, CardCondition (4 * U ^ 2) (s b) := fun b m => by
    have gMemIdeal := hUnionEqMemUnion (Finset.mem_union_left _ m)
    obtain ⟨α, i, q, rfl⟩ := (hP b).1 m
    obtain ⟨t, t0, o⟩ := arithmeticActionInProof_2 (b3Impl (S.C D₀)) (r1 q) pxImpl.1
    obtain ⟨n0, u, u0, a⟩ := cardCondition_12 pxImpl.1 hx
    exact cardCondition_3 (hs _ gMemIdeal _ ((pl _ _ _ _ _ _ _ _ _ _ (pb α i)).1 _ (addSubgroupMembership (r1 q) pxImpl.1) X (by linarith) (supIdentityEqNone em gMemIdeal)
      ⟨o ▸ smul_ne_zero t0 n0, u / t, div_ne_zero u0 t0, fun i => by
        rw [o, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ t0]; exact a i⟩))
      (by nlinarith [mul_le_mul hLeAddSelfIdentity_2 ratFunc_23 (by linarith) (by linarith)])
  obtain ⟨hyInProof_2, l', fr⟩ := fb Γ N lamIdentity
  have b0Impl := (hP _).2 ⟨ι, i0, (r2 1 (one_mem _)).choose, rfl⟩
  have hLogEqLogLeLog_38 : Real.log N ≤ X := (Real.log_le_log (Nat.cast_pos.2 lamIdentity.1) (Nat.cast_le.2 (Nat.le_of_dvd lv.1 ‹_›))).trans valueEqZero_22
  obtain ⟨K, K0, F, submoduleZMod_2, starIdentitySubEqAddNeg, signIdentity, aevalEqPolynomial, zMod_10⟩ := aux D Γ N w _ (4 * U ^ 2) s 𝔇 β h totalDegreeIffEval ⟨⟨ρ, _, z, (instIsUltrametricDistMatrix _ le_rfl).trans UY, em, logDetEqMax,
    etaleCoordinates_3 cs UY⟩, wr, lamIdentity, by linarith, by linarith, hUnionEqMemUnion, _, Finset.mem_union_left _ b0Impl, hp _ b0Impl⟩
    (P₀.filter (· ∈ EncArrTopEncData S k y x M A)) ((Finset.filter_subset _ _).trans Finset.subset_union_left) hyInProof_2 d Z _
    (2 * (⌊mvPolynomialPowerSeries c₂ U⌋₊ + 1) + 1) 0 (fun b m => hp b (Finset.mem_filter.1 m).1)
    (differentiableOnIdentity.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b (Finset.mem_filter.1 m).2⟩)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ mvPolynomialPowerSeries c₂ U by rw [mvPolynomialPowerSeries]; positivity)
        push_cast
        gcongr
        exact this) (he U U2Impl)) d.cast_nonneg) factorialBound)
  have matrixInProof_30 : ∀ α ∈ A', ∀ δ ∈ D₀.subMembership (M ^ 3), ∃ γ ∈ Γ, ∀ u, aevalIff_2 α (arithmeticAction δ u) = arithmeticAction γ (aevalIff_2 α u) :=
    fun α i δ q => ((addIdentityMatrix D₀ D _ X Γ M A' hAuxInProof_5 s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun u => by
      rw [← aevalIffEqArithmeticAction_2, ← aevalIffIdentity, o.2, aevalIffIdentity, aevalIffEqArithmeticAction_2]⟩
  have specialisesElim : ∀ α ∈ A, ∃ g ∈ s₁, ValuationLamCondition D F (aevalIff_2 α (aevalIff_2 g y)) K := fun α i => by
    by_contra! no
    obtain ⟨k', G, prodEqZero, subgroupInProof_16, instLogDetMax, realInProof_41, hSubGt_2⟩ := aevalEqPolynomial K (s₁.image fun g => aevalIff_2 α (aevalIff_2 g y)) (fun b m => Finset.mem_union_right _
      ((hP' b).2 ⟨α, sub i, Finset.mem_image.1 m⟩)) fun b m => let ⟨g, a, e⟩ := Finset.mem_image.1 m; e ▸ no g a
    obtain ⟨ψ, h1, h2, h3⟩ := (pl _ _ _ _ _ _ _ _ _ _ (pb α (sub i))).2 _ _ G subgroupInProof_16.1.1 ((derivationMvPolynomial _ _ _ _ _ _ _ _ _ _ z one_pos instLogDetMax).1 sz)
    obtain ⟨g, c, -, z0⟩ := lp X _ _ k x y p v E 1 _ ((K + K) * (⌊mvPolynomialPowerSeries c₂ U⌋₊ + 1)) (fun _ => ψ) iffSubringSubMembership pxImpl pyImpl hy vIdentity_4 (by positivity) st
      (fun _ => ⟨h1, h2⟩) (fun γ c t t' g1 g2 cg => by
        obtain ⟨q, a⟩ := r2 γ c
        obtain ⟨γ', c', e1⟩ := matrixInProof_30 α (sub i) _ a
        have gMemIdeal := addSubgroupMembership c pxImpl.1
        refine ⟨0, (h3 _ gMemIdeal).2 _ (hSubGt_2 _ ((pb α (sub i)).1.2 _ gMemIdeal) _ ?_)⟩
        change ValuationLamCondition D F (aevalIff_2 α _) _
        rw [← inv_mul_cancel_right γ (r q), arithmeticActionIdentity, e1]
        exact ((compContinuousWithinAt_2 D).2.2 Γ lv.2.2.2 _ F submoduleZMod_2 γ' c' _ ((pb α (sub i)).1.2 _ (addSubgroupMembership (r1 q) pxImpl.1)) _).2 ((congrArg _ (by ring)).mp
          (starIdentitySubEqAddNeg _ (Finset.mem_filter.2 ⟨(hP _).2 ⟨α, sub i, q, rfl⟩, α, i, r q, r1 q, t, t', g1, g2,
            AdelicGaloisAction.expSym_2 (AdelicGaloisAction.expSym_5 AdelicGaloisAction.expSym_3 (AdelicGaloisAction.isSymmInProof ((subMembershipIff c (r1 q)).1 a))) cg, rfl⟩)))) (by
        have := logBound_20 (c := c₂) U2Impl (show (0 : ℝ) < K + K by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg
          (by positivity) ρ.cast_nonneg (injectiveNeSubmatrix.trans ratFunc_23) prodEqZero (instIsUltrametricDistMatrix w₁ (le_self_add.trans lw)) hLeAddSelfIdentity_2
          (mvPolynomialEqDet (X + 2) c₃ (by positivity) (by linarith) (by omega)) submoduleInProof_160
        push_cast
        simpa only [mul_one] using this)
    replace z0 := (h3 _ (c.1.2 _ pyImpl.1)).1 z0
    obtain ⟨δ, c1, g, m, rfl⟩ := e₁ g c
    obtain ⟨γ, c2, e1⟩ := matrixInProof_30 α (sub i) δ c1
    have := subgroupInProof_16.2 γ⁻¹ (inv_mem c2) _ (addSubgroupMembership (lv.2.2.2 c2) (hUnionEqMemUnion (Finset.mem_union_right _ ((hP' _).2 ⟨α, sub i, g, m, rfl⟩))))
    rw [AdelicGaloisAction.arithmeticActionIdentity_2, ← e1, ← aevalIffEqArithmeticAction_2 δ, ← aevalIffIdentity (isAlgebraicIff δ.1), show G (aevalIff_2 α (aevalIff_2 (isAlgebraicIff δ.1 * g) y)) = 0 from z0, mul_zero] at this
    exact realInProof_41 _ (Finset.mem_image_of_mem _ m) this
  obtain ⟨j, G, j1Impl, g1, g2, continuousLinearMapInProof⟩ := zMod_10 (by_contra fun o => (signIdentity hyInProof_2 (fun b m => ⟨1, one_mem _, b, m, (arithmeticActionEqEval b).symm⟩) l' fr).elim
    fun b a => a.2 (AuxiliaryModularForms.A.valuationIdentityIdentity_25 (f := fun _ => 0) (fun y m => (not_not.1 fun u => o ⟨y, m, u⟩).symm) (Asymptotics.isBigO_zero _ _)))
  obtain ⟨m, m1, f, f1, f2, f3Impl⟩ := isSaturatedComapDistinct cn addBound_2 addBound_3 cls E v.hp.1 (cp.coprime_dvd_left lv.2.1) g1 g2
  have inlInr_2 : (0 : ℝ) ≤ N := N.cast_nonneg
  refine ⟨_, f, le_trans ?_ ((heImpl _ (by linarith)).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))), f1, f2,
    fun α i => ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul (j1Impl.trans (by gcongr; linarith)) ((Nat.cast_le.2 m1).trans (by rw [Nat.cast_pow]; gcongr; linarith))
      m.cast_nonneg (by positivity)
  obtain ⟨g, a, o⟩ := specialisesElim α i
  obtain ⟨g', a', e1⟩ := (addIdentityMatrix D₀ D _ X Γ M A' hAuxInProof_5 s0 α (sub i)).2 p E v.hp.1 cp g (m₁ a)
  obtain ⟨t, rfl⟩ := lv.2.1
  refine f3Impl g' ⟨a'.1, a'.2.1, eqvIffResidueIdentity.2 ((eqvIffResidueIdentity.1 a'.2.2).imp fun _ ⟨T, u, u'⟩ => ⟨_, nsmul_mem u t, u'.trans (mul_smul _ _ _)⟩)⟩ _
    ((pb α (sub i)).1.2 _ pyImpl.1) ?_
  rw [← aevalIffIdentity, ← e1, aevalIffIdentity]
  exact continuousLinearMapInProof _ (Finset.mem_union_right _ ((hP' _).2 ⟨α, sub i, g, a, rfl⟩)) o

end PureShimura.AuxiliaryModularForms.E1Impl
