import P.PadicFrobeniusMethod.WeightSupportedMatrices.IsNilpotentExpEqSum
import P.PureShimuraVarieties.SymplecticEmbeddings.TopologicalClosureCosSqArctan
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal
import P.PureShimuraVarieties.AdelicGaloisAction.IsAlgebraicFinrankBoundMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.B
open Matrix
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (MvPolynomialIsHomogeneousCondition)
open Lie (IsUnitCondition)
open E.TraceCompCommExtIffMulVecTheory (prodGt mvPolynomialIff_2 polynomialEqCastHom mulIdentity_40)
open IsUltrametricDist
variable {n : ℕ} {L : LieLattice n}

theorem isOpenMemTarget (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : SubLieCondition) (hk : (isKillingDistinct L ℚ).det ≠ 0) {F : Type} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F]
    [CharZero F] {g : FlipCondition n F} (a : IsUnitCondition L g) {r : ℝ} (tendstoGtAtTop : 0 ≤ r) (hr : ∀ l : ℕ, (l + 1).Prime → r ^ l < ‖(l + 1 : F)‖)
    (h : ∀ i j, ‖(g - 1) i j‖ ≤ r) : g ∈ U L F := by
  have r1 : r < 1 := ((pow_one r).symm.trans_lt (hr 1 Nat.prime_two)).trans_le (by
    rw [← Nat.cast_succ]; exact norm_natCast_le_one F _)
  have n1 : ∀ u : F, ‖u - 1‖ ≤ r → ‖u‖ = 1 := fun u e => by
    have := norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by rw [norm_one]; exact (e.trans_lt r1).ne)
    rwa [sub_add_cancel, norm_one, max_eq_right (e.trans r1.le)] at this
  let Γ : Subgroup Fˣ :=
    { carrier := {u | ‖u.1 - 1‖ ≤ r}
      one_mem' := by simpa using tendstoGtAtTop
      mul_mem' := fun {u v} a b => by
        rw [Set.mem_setOf_eq, Units.val_mul, show u.1 * v.1 - 1 = u.1 * (v.1 - 1) + (u.1 - 1) by ring]
        exact (norm_add_le_max _ _).trans (max_le (by rw [norm_mul, n1 _ a, one_mul]; exact b) a)
      inv_mem' := fun {u} a => by
        rw [Set.mem_setOf_eq, ← one_mul ‖_‖, ← n1 _ a, ← norm_mul, mul_sub, Units.mul_inv, mul_one, norm_sub_rev]
        exact a }
  haveI : IsMulTorsionFree Γ := .of_not_isOfFinOrder fun b b1Impl b2Impl => by
    obtain ⟨l, l1, l2Impl⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 b1Impl)
    have o := IsPrimitiveRoot.orderOf (b ^ (orderOf b / l))
    rw [orderOf_pow_orderOf_div b2Impl.orderOf_pos.ne' l2Impl] at o
    generalize b ^ (orderOf b / l) = c at o
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero l1.ne_zero
    refine (hr l l1).not_ge ?_
    rw [← (o.map_of_injective (f := (Units.coeHom F).comp Γ.subtype)
      (Units.val_injective.comp Subtype.val_injective)).prod_one_sub_pow_eq_order, norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => r) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans_eq (by simp)
    rw [← map_pow, norm_sub_rev]
    exact (c ^ (i + 1)).2
  obtain ⟨s, e, -, -, s1, s2, -, e1, rfl, e2, -⟩ := matrixMvPolynomial n L F hk g a
  refine mul_mem (vEqAlgebraicIndependent arithmeticActionIdentity_3 hk s1.2 s2.iSup_eigenspace_eq_top Γ fun μ ⟨v, o, c⟩ => ?_) (expMembership_7 e1)
  obtain ⟨k, k1Impl, k2Impl⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => ad L F e ^ k *ᵥ v = 0)
    (by rwa [pow_zero, one_mulVec]) (e1.imp fun k z => by rw [z, zero_mulVec])
  have c' : s *ᵥ ad L F e ^ k *ᵥ v = μ • ad L F e ^ k *ᵥ v := by
    rw [mulVec_mulVec, powIdentity_65 ((s1.2 e).trans (by rw [e2])), ← mulVec_mulVec, c, mulVec_smul]
  rw [pow_succ', ← mulVec_mulVec] at k2Impl
  generalize ad L F e ^ k *ᵥ v = w at k1Impl k2Impl c'
  have t := expIdentity_16 (A := (0 : FlipCondition 1 F)) (W := replicateCol (Fin 1) w) .zero e1 (by
    rw [Matrix.mul_zero, ← replicateCol_mulVec, k2Impl, replicateCol_zero])
  rw [exp_zero, Matrix.mul_one, ← replicateCol_mulVec, replicateCol_inj] at t
  obtain ⟨j, hj⟩ := Function.ne_iff.1 k1Impl
  haveI : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖w i‖
  have b : ‖∑ j, (s * exp (ad L F e) - 1) i j * w j‖ ≤ r * ‖w i‖ := norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i j) (hi j) (norm_nonneg _) tendstoGtAtTop)
  replace b : ‖((s * exp (ad L F e) - 1) *ᵥ w) i‖ ≤ r * ‖w i‖ := b
  rw [sub_mulVec, ← mulVec_mulVec, ← t, c', one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_one_mul, norm_mul] at b
  have b' := le_of_mul_le_mul_right b ((norm_pos_iff.2 hj).trans_le (hi j))
  exact ⟨⟨.mk0 μ (norm_ne_zero_iff.1 ((n1 _ b').trans_ne one_ne_zero)), b'⟩, rfl⟩

theorem matrixMembership_14 {D : Dt} (notBallCountable : E.SubfieldExplicitInequalities D) {α : FlipCondition D.n ℚ} {specCommRingCat_9 : FlipCondition D.n ℂ} (k : ∀ x, ∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ specCommRingCat_9 *ᵥ x = 0)
    (h : specCommRingCat_9 ∈ prodGt D.L ℂ ∧ specCommRingCat_9 * specCommRingCat_9 = specCommRingCat_9 ∧ ∃ u ∈ U D.L ℂ, (1 - specCommRingCat_9) * matrixInProof_3.idealEqFinrank α = (1 - specCommRingCat_9) * u) : matrixInProof_3.idealEqFinrank α ∈ U D.L ℂ := by
  obtain ⟨η, m, aevalEqZero⟩ := (InvImage.wf (fun η : FlipCondition D.n ℂ => LinearMap.range η.mulVecLin) wellFounded_lt).has_min
    {η | η ∈ prodGt D.L ℂ ∧ η * η = η ∧ ∃ u ∈ U D.L ℂ, (1 - η) * matrixInProof_3.idealEqFinrank α = (1 - η) * u} ⟨specCommRingCat_9, h⟩
  obtain ⟨c, i, u, u1, primrecGtUnpair⟩ := m
  have le : ∀ η', (η' ∈ prodGt D.L ℂ ∧ η' * η' = η' ∧ ∃ u ∈ U D.L ℂ, (1 - η') * matrixInProof_3.idealEqFinrank α = (1 - η') * u) → η' * η = η := by
    rintro η' ⟨c', i', v, v1, v2⟩
    have cm := mulIdentity_40 D.mem c c'
    obtain ⟨u', a1, a2, a3⟩ := mulIdentity_711 (sub_mem (one_mem _) c) (by rw [sub_mul, one_mul, mul_sub, mul_one, i, sub_self, sub_zero]) u1
    obtain ⟨v', b1Impl, b2Impl, b3Impl⟩ := mulIdentity_711 c i v1
    rw [sub_sub_cancel] at a3
    have e := (LinearMap.range_comp_le_range η'.mulVecLin η.mulVecLin).eq_of_not_lt (mulVecLin_mul η η' ▸ aevalEqZero (η * η')
      ⟨mul_mem c c', by rw [mul_assoc, ← mul_assoc η', ← cm, mul_assoc, i', ← mul_assoc, i], _, mul_mem a1 b1Impl, by
        have t := mulIdentity_274 (sub_mem (one_mem _) c) u1
        linear_combination (norm := noncomm_ring) primrecGtUnpair - a2 * v' - t * v' - u * b3Impl + t + η * v2 - (1 - η') * a3 * v' - (1 - η') * b2Impl
          + cm * (u' * v' - v)⟩)
    refine ext_iff_mulVec.2 fun x => ?_
    obtain ⟨y, hy⟩ := e.ge ⟨x, rfl⟩
    rw [← mulVec_mulVec, show η *ᵥ x = η *ᵥ η' *ᵥ y from hy.symm, mulVec_mulVec _ η, cm, mulVec_mulVec, ← mul_assoc, i']
  have cjImpl : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix η ∈ prodGt D.L ℂ ∧ σ.mapMatrix η * η = η := fun σ => by
    have c' : σ.mapMatrix η ∈ prodGt D.L ℂ := mvPolynomialIff_2.2 fun x => by
      rw [show ad D.L ℂ x = σ.mapMatrix (ad D.L ℂ (σ.symm ∘ x)) from ((algebraMapIdentity_2 σ.toRingHom _).trans (congrArg _
        (funext fun i => σ.apply_symm_apply _))).symm, ← map_mul, ← map_mul, mvPolynomialIff_2.1 c]
    refine ⟨c', le _ ⟨c', by rw [← map_mul, i], σ.mapMatrix u, mapMatrixMapOneMem σ.toRingHom u1, ?_⟩⟩
    rw [← map_one σ.mapMatrix, ← map_sub, ← map_mul, ← primrecGtUnpair, map_mul]
    exact congrArg _ (Matrix.ext fun _ _ => (map_ratCast σ _).symm)
  choose a ha using fun j i => GaloisActionOnPoints.CosAddSinAddTheory.aIdentity_6 (SiegelModularVarieties.F.isAlgebraicFinrankBoundMap SiegelModularVarieties.F.cardinalInProof) (c := η i j) fun σ => by
    have := congrArg σ.mapMatrix (cjImpl σ.symm).2
    rw [map_mul, ← RingEquiv.mapMatrix_symm, RingEquiv.apply_symm_apply, mulIdentity_40 D.mem c (cjImpl σ).1, (cjImpl σ).2] at this
    exact (congrFun₂ this i j).symm
  have z : η = 0 := Matrix.ext fun i j => by
    have e : η *ᵥ Pi.single j 1 = comapIdentity (isAdicCompleteIdeal (a j)) := funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, ha]
    rw [← ha, notBallCountable (a j) fun y m => funext fun i => Complex.ofReal_eq_zero.1 (by
      have := k (η *ᵥ Pi.single j 1) y m
      rw [mulVec_mulVec _ specCommRingCat_9, le _ h, e, Dt.ofRealIdentity_2, PureShimura.L.comapIdentityEqOfRealHom, ← PureShimura.L.comapIdentityEqOfReal] at this
      exact congrFun this i)]
    exact Rat.cast_zero
  rw [z, sub_zero, one_mul, one_mul] at primrecGtUnpair
  exact primrecGtUnpair ▸ u1

theorem topEquivFin : PrimeSubmonoidCondition := fun rel aut n l H σ => by
  obtain ⟨c, -, rel⟩ := rel n l H σ
  obtain ⟨c', -, aut⟩ := aut n l H σ
  have ok : ∀ c, ChevalleyGroups.SubringLamCondition c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  obtain ⟨r1, r2, addBound⟩ := rel ⊤ ℂ ⊤ (ok c)
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  let A : Subgroup (FlipCondition n ℂ)ˣ := ⟨⟨⟨{g | MvPolynomialIsHomogeneousCondition H.L g.1}, MvPolynomialIsHomogeneousCondition.mul⟩, ChevalleyGroups.submonoidDepCondition⟩, fun {g} h => MvPolynomialIsHomogeneousCondition.fderivIdentity h g.mul_inv⟩
  let φ : A →* FlipCondition n ℂ := (Units.coeHom _).comp A.subtype
  have ijImpl : Function.Injective φ := Units.val_injective.comp Subtype.val_injective
  have natDegreeEqQ : ∀ g, IsUnitCondition H.L g → ∃ a, φ a = g := fun g h => ⟨⟨h.1.unit, h.2⟩, rfl⟩
  have lieLeNorm : ∀ a, (φ a)⁻¹ = φ a⁻¹ := fun a => (coe_units_inv a.1).symm
  let B : Subgroup A := ⟨(ChevalleyGroups.G H ⊤ ⊤).comap φ, fun {a} h => let ⟨_, m, e⟩ := (r2 _ h).2.2
    show φ a⁻¹ ∈ ChevalleyGroups.G H ⊤ ⊤ by rw [← lieLeNorm, inv_eq_right_inv e]; exact m⟩
  choose δ d1 k k1Impl k2Impl using fun a : A => ((aut ℂ (ok c') (φ a)).1 ⟨a.1.isUnit, a.2⟩).exists
  rw [r1] at k1Impl
  haveI : Finite (A ⧸ B) := .of_injective (fun x => (⟨δ x.out, d1 _⟩ : 𝒟)) fun x y e => by
    rw [← x.out_eq', ← y.out_eq']
    obtain ⟨k', m, i⟩ := (r2 _ (k1Impl x.out)).2.2
    suffices z : φ (x.out⁻¹ * y.out) = k' * k y.out from QuotientGroup.eq.2 (show φ _ ∈ ChevalleyGroups.G H ⊤ ⊤ by
      rw [z]; exact mul_mem m (k1Impl y.out))
    refine x.out.1.isUnit.mul_left_cancel (smul_right_injective _ (Nat.cast_ne_zero.2 c'.factorial_ne_zero : (_ : ℂ) ≠ 0) ?_)
    show _ • (φ _ * _) = _ • (φ _ * _)
    rw [← map_mul, mul_inv_cancel_left, ← smul_mul_assoc, k2Impl, k2Impl, mul_assoc, ← mul_assoc (k _), i, one_mul,
      show δ x.out = δ y.out from congrArg Subtype.val e]
  haveI : B.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have inlInr_2 : B.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have finrankEqSubmodule : ∀ h ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring ℂ), h ^ B.normalCore.index ∈ B.normalCore.toSubmonoid.map φ := fun h m =>
    let ⟨a, e⟩ := natDegreeEqQ h (r2 h m).1; ⟨_, B.normalCore.pow_index_mem a, e ▸ map_pow φ a _⟩
  have le : ChevalleyGroups.G H ⊤ (⊤ : Subring ℂ) ≤ B.normalCore.toSubmonoid.map φ := by
    generalize B.normalCore.index = N at inlInr_2 finrankEqSubmodule
    refine sup_le (Submonoid.closure_le.2 ?_) (Submonoid.closure_le.2 ?_)
    · rintro _ ⟨ν, z, -, -, rfl⟩
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq z.1 (Nat.pos_of_ne_zero inlInr_2)
      obtain ⟨r, rfl⟩ : IsUnit r := (ne_zero_pow inlInr_2 (hr.trans_ne z.ne_zero)).isUnit
      obtain rfl : r ^ N = z := Units.ext hr
      exact Set.mem_of_eq_of_mem (map_pow (⟨⟨H.finrankEqSubmodule ν, ChevalleyGroups.singleIdentity_10 ν⟩, fun a b => (ChevalleyGroups.ofIsomorphicEquiv ν a b).symm⟩ : ℂˣ →* _) r N)
        (finrankEqSubmodule _ (Submonoid.mem_sup_left (Submonoid.subset_closure ⟨ν, r, trivial, trivial, rfl⟩)))
    · rintro _ ⟨i, o, -, a, -, rfl⟩
      have e : ∀ (b : ℂ) (k : ℕ), ChevalleyGroups.x H i (k * b) = ChevalleyGroups.x H i b ^ k := fun b k => by
        induction k with
        | zero => rw [Nat.cast_zero, zero_mul, ChevalleyGroups.oneIdentity_9, pow_zero]
        | succ k ih => rw [pow_succ, ← ih, (addBound i o).1, Nat.cast_succ, add_one_mul]
      rw [← mul_div_cancel₀ a (Nat.cast_ne_zero.2 inlInr_2), e]
      exact finrankEqSubmodule _ (Submonoid.mem_sup_right (Submonoid.subset_closure ⟨i, o, trivial, _, trivial, rfl⟩))
  haveI nb : B.Normal := ⟨fun a m g => let ⟨_, m', e⟩ := le m; ijImpl e ▸ m' g⟩
  refine ⟨B.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun g h => ?_, Function.extend φ
    (fun a => Finite.equivFin (A ⧸ B) a) fun _ => Finite.equivFin (A ⧸ B) 1, fun g g' h h' e => ?_⟩
  · obtain ⟨a, rfl⟩ := natDegreeEqQ g h
    refine ⟨map_pow φ a _ ▸ B.pow_index_mem a, fun k m => ?_⟩
    obtain ⟨b, rfl⟩ := natDegreeEqQ k (r2 k m).1
    rw [lieLeNorm, ← map_mul, ← map_mul]
    exact nb.conj_mem b m a
  · obtain ⟨a, rfl⟩ := natDegreeEqQ g h
    obtain ⟨b, rfl⟩ := natDegreeEqQ g' h'
    replace e := (ijImpl.extend_apply _ _ a).symm.trans (e.trans (ijImpl.extend_apply _ _ b))
    rw [lieLeNorm, ← map_mul]
    exact nb.mem_comm (QuotientGroup.eq.1 (Equiv.injective _ e).symm)

theorem addBound_29 (topEquivFin : IntegralBoundCenCondition) {l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} (σ : ChevalleyGroups.Std H) : U H.L ℂ ≤ ChevalleyGroups.G H ⊤ ⊤ := fun _ =>
  submonoidClosureInduction (P := (· ∈ ChevalleyGroups.G H ⊤ ⊤)) (one_mem _) (fun x a => by
    obtain ⟨N, inlInr_2, h, -⟩ := topEquivFin n l H σ
    have b : IsNilpotent (ad H.L ℂ ((N : ℂ)⁻¹ • x)) := by rw [PureShimura.L.matrixMapSmulEq]; exact a.smul _
    have := (h _ (expInProof_56 b)).1
    rwa [← expIdentity_58 b, PureShimura.L.matrixMapSmulEq, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 inlInr_2.ne')] at this)
    fun _ _ _ _ => mul_mem

end PureShimura.PadicFrobenius.B
