import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.InterpolationDeterminants.NonemptyOfSumNeZeroAddOrderOf
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.ContDiffPosOutBoundedContinuousData
open Module Matrix Set
variable {ι T D Y : Type} {u v w : ι → Q}

theorem elimInvNeZero (h : IdealIndRenameBindData u v) : IdealIndRenameBindData v u := h.elim fun c p => ⟨c⁻¹, inv_ne_zero p.1, by rw [p.2, inv_smul_smul₀ p.1]⟩
theorem mulNeZeroSmulSmul_2 (h : IdealIndRenameBindData u v) (h' : IdealIndRenameBindData v w) : IdealIndRenameBindData u w := by
  obtain ⟨c, p, rfl⟩ := h
  obtain ⟨c', q, rfl⟩ := h'
  exact ⟨c * c', mul_ne_zero p q, smul_smul _ _ _⟩
theorem mapNeZeroMapMul (s : Q ≃+* Q) (h : IdealIndRenameBindData u v) : IdealIndRenameBindData (s ∘ u) (s ∘ v) := by
  obtain ⟨c, p, rfl⟩ := h
  exact ⟨s c, (map_ne_zero s).2 p, funext fun i => map_mul s c (v i)⟩
theorem mulLeftCommMapDiv (h : IdealIndRenameBindData u v) : IdealIndRenameBindData (evalEqSum w u) (evalEqSum w v) := by
  obtain ⟨c, p, rfl⟩ := h
  exact ⟨c, p, funext fun i => mul_left_comm (w i.1) c (v i.2)⟩
theorem mapDivMulDivMulLeftEq {s s' : Q ≃+* Q} (h : IdealIndRenameBindData (s ∘ u) (s' ∘ u)) (i o : ι) : s (u i / u o) = s' (u i / u o) := by
  obtain ⟨c, p, e⟩ := h
  have e' : ∀ j, s (u j) = c * s' (u j) := congrFun e
  rw [map_div₀, map_div₀, e', e', mul_div_mul_left _ _ p]
variable [Fintype ι]
theorem iffSmulApplySmulEqMul_2 (h : IdealIndRenameBindData u v) (n : ℕ) (p : subringInProof_4 n ι) : p ⬝ᵥ optionEquivLeftEqZero n u = 0 ↔ p ⬝ᵥ optionEquivLeftEqZero n v = 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  have e : optionEquivLeftEqZero n (c • v) = c ^ n • optionEquivLeftEqZero n v := funext fun j => by
    simp only [optionEquivLeftEqZero, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e, dotProduct_smul, smul_eq_zero, or_iff_right (pow_ne_zero n c0)]
theorem rowIdentity_4 {y y' : Y → ι → Q} (φ : Y → Y) (h : ∀ z, IdealIndRenameBindData (y' z) (y (φ z))) (n : ℕ) (A : Set Y) : rowInProof_2 n y' A = φ ⁻¹' rowInProof_2 n y (φ '' A) :=
  Set.ext fun z => forall_congr' fun p => imp_congr ((forall₂_congr fun a _ => iffSmulApplySmulEqMul_2 (h a) n p).trans
    (forall_mem_image (p := fun a => p ⬝ᵥ optionEquivLeftEqZero n (y a) = 0)).symm) (iffSmulApplySmulEqMul_2 (h z) n p)
theorem freeAlgebraLePow (s : Q ≃+* Q) (w : ι → Q) (n : ℕ) (p : subringInProof_4 n (ι × ι)) : ∃ p' : subringInProof_4 n ι, ∀ u, p ⬝ᵥ optionEquivLeftEqZero n (evalEqSum w (s ∘ u)) = s (p' ⬝ᵥ optionEquivLeftEqZero n u) := by
  classical
  refine ⟨∑ j, Pi.single (Prod.snd ∘ j) (s.symm (p j * optionEquivLeftEqZero n w (Prod.fst ∘ j))), fun u => ?_⟩
  rw [sum_dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [single_dotProduct, map_mul, s.apply_symm_apply]
  simp only [optionEquivLeftEqZero, evalEqSum, map_prod, Finset.prod_mul_distrib, Function.comp_apply, mul_assoc]

variable [AddCommGroup T] [AddCommGroup D] {k : intermediateFieldAlgebraicNumbers_2} {R β : ℕ} {x : T → ι → Q} {ξ : D → ι → Q} {τ : D →+ T}

theorem ackMembership (canonicalHeights_27 : FiniteDimensionalFinrankCondition_4) (overSpec : FiniteDimensionalFinrankCondition) (M : FiniteDimensionalCardInjAckData k R β x ξ τ) (x0 : ∀ a, x a ≠ 0) {s : Q ≃+* Q} {Z l : ℕ} {S : Set T} {t U : ℝ} (singleMembership : AddSubgroupEncardCondition x R)
    (hZImpl : finrank ℚ k + 1 ≤ Z) (smImpl : subringInProof_5 k x S t U) (pMemIdeal : ∀ a ∈ AddSubgroup.closure S, subringMvPolynomial_3 k (x a)) (polynomialMvPolynomial : intermediateFieldInProof k s (U / Z)) (pl : l.Prime) {b : T} (hb : l • b = 0)
    (hU : ((Z * l ^ (R + 1) : ℕ) : ℝ) ^ mapDomainEqDegree 4 R * (t + 1) ≤ U) (h : ∀ n ≤ (Z * l ^ (R + 1)) ^ mapDomainEqDegree 3 R,
      rowInProof_2 n (matrixLog x s) (ringHomEqSupport (AddSubgroup.closure S) b) = rowInProof_2 n (matrixLog x s) (ringHomEqSupport (AddSubgroup.closure S) 0)) : b = 0 := by
  classical
  have := M.fd
  have : NeZero l := ⟨pl.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Q l
  obtain ⟨P, hP, H⟩ := polynomialMvPolynomial
  choose! a σ h1 h2 h3 using H
  choose ρ hρ using overSpec ι T D k R β x ξ τ M
  obtain ⟨C, c1, c2⟩ : ∃ C : Finset (T × Q), C.card ≤ l ^ (R + 1) ∧ ∀ (c : T) (γ : Q ≃+* Q), l • c = 0 → (c, γ ζ) ∈ C := by
    have e := singleMembership.2 l pl.pos
    have f := finite_of_encard_le_coe e
    rw [f.encard_eq_coe_toFinset_card, Nat.cast_le] at e
    refine ⟨f.toFinset ×ˢ (Polynomial.nthRoots l (1 : Q)).toFinset, ?_, fun c γ z => Finset.mem_product.2 ⟨f.mem_toFinset.2 z,
      Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots pl.pos).2 (by rw [← map_pow, hζ.pow_eq_one, map_one]))⟩⟩
    rw [Finset.card_product, pow_succ]
    exact Nat.mul_le_mul e ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots l 1))
  have ex : ∀ p, ∃ r : T ≃+ T, p ∈ P → ∀ c, IdealIndRenameBindData (σ p ∘ x c) (s ∘ x (r c)) := fun p => by
    by_cases m : p ∈ P
    · refine ⟨ρ ((σ p).trans s.symm) fun z e => by rw [RingEquiv.trans_apply, h3 p m z e, s.symm_apply_apply], fun _ c => elimInvNeZero (mulNeZeroSmulSmul_2 (mapNeZeroMapMul s (hρ _ _ c)) ?_)⟩
      exact ⟨1, one_ne_zero, funext fun i => (s.apply_symm_apply _).trans (one_mul _).symm⟩
    · exact ⟨.refl T, fun m' => (m m').elim⟩
  choose r hr using ex
  have SubalgebraAddBoundMatrixIdentityData : (0 : ℝ) < Z := Nat.cast_pos.2 (by omega)
  obtain ⟨q, hq, P', w1Impl, w2Impl⟩ := logPos_2 P C (fun p => ((r p).symm b, σ p ζ)) (fun p => Real.log p) (fun p _ => c2 _ _ (by rw [← map_nsmul, hb, map_zero]))
    (div_pos (one_pos.trans_le smImpl.2.1) SubalgebraAddBoundMatrixIdentityData) c1 hP
  obtain ⟨c, rfl⟩ := (r q).surjective b
  have hc : l • c = 0 := (r q).injective (by rw [map_nsmul, hb, map_zero])
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (x0 c)
  obtain ⟨k', k1Impl, k2Impl, k3, k4, k5⟩ := detIdentity_2 (k := k) ((finite_range fun i => x c i / x c o).insert ζ) C (fun γ e => (ρ γ e c, γ ζ))
    (fun γ e => c2 _ _ (by rw [← map_nsmul, hc, map_zero])) fun γ e γ' e' z => forall_mem_insert.2 ⟨congrArg Prod.snd z, forall_mem_range.2 fun i =>
      mapDivMulDivMulLeftEq (mulNeZeroSmulSmul_2 (elimInvNeZero (hρ γ e c)) (by rw [show ρ γ e c = ρ γ' e' c from congrArg Prod.fst z]; exact hρ γ' e' c)) i o⟩
  have fx : ∀ g ∈ AddSubgroup.closure S, r q g = g := fun g m => by
    obtain ⟨y, y1Impl, y2⟩ := pMemIdeal g m
    have e : σ q ∘ y = s ∘ y := funext fun i => h3 q hq _ (y1Impl i)
    have e1 := mapNeZeroMapMul s.symm (mulNeZeroSmulSmul_2 (elimInvNeZero (hr q hq g)) (mulNeZeroSmulSmul_2 (e ▸ mapNeZeroMapMul (σ q) y2) (elimInvNeZero (mapNeZeroMapMul s y2))))
    have e2 : ∀ z : ι → Q, s.symm ∘ s ∘ z = z := fun z => funext fun i => s.symm_apply_apply _
    rw [e2, e2] at e1
    exact M.inj _ _ e1
  have im : ∀ g, (fun z : T × T => (z.1, r q z.2)) '' ringHomEqSupport (AddSubgroup.closure S) g = ringHomEqSupport (AddSubgroup.closure S) (r q g) := fun g =>
    (image_image _ _ _).trans (image_congr fun z m => by rw [map_add, fx z m])
  have l1 : l ≤ l ^ (R + 1) := Nat.le_self_pow (Nat.succ_ne_zero R) l
  rw [canonicalHeights_27 ι T D k R β x ξ τ M k' (σ q) l (Z * l ^ (R + 1)) c ζ S t U k1Impl k3
    ((add_le_add (k4.trans (Nat.mul_le_mul_left _ c1)) l1).trans ((Nat.succ_mul _ _).ge.trans (Nat.mul_le_mul_right _ hZImpl)))
    ⟨smImpl.1, smImpl.2.1, fun g m => ⟨(smImpl.2.2.1 g m).1.imp fun y e => ⟨fun i => k1Impl (e.1 i), e.2⟩, (smImpl.2.2.1 g m).2⟩, smImpl.2.2.2⟩ hU
    ⟨P', by rw [Nat.cast_mul, ← div_div]; exact w1Impl, fun p m => ⟨a p (w2Impl p m).1, σ p, h1 p (w2Impl p m).1, h2 p (w2Impl p m).1, k5 _ _
      (fun z e => (h3 p (w2Impl p m).1 z e).trans (h3 q hq z e).symm) (forall_mem_insert.2 ⟨congrArg Prod.snd (w2Impl p m).2, forall_mem_range.2 fun i =>
        mapDivMulDivMulLeftEq (mulNeZeroSmulSmul_2 (hr p (w2Impl p m).1 c) ?_) i o⟩)⟩⟩ pl hc hζ (k2Impl (mem_insert _ _))
    ⟨fun i => x c i / x c o, fun i => k2Impl (mem_insert_of_mem _ ⟨i, rfl⟩), x c o, ho, funext fun i => (mul_div_cancel₀ _ ho).symm⟩ fun n e => ?_, map_zero]
  · have e : (r p).symm (r q c) = (r q).symm (r q c) := congrArg Prod.fst (w2Impl p m).2
    rw [(r q).symm_apply_apply, (r p).symm_apply_eq] at e
    rw [← e]
    exact elimInvNeZero (hr q hq c)
  · have f := rowIdentity_4 (y := matrixLog x s) (y' := matrixLog x (σ q)) (fun z => (z.1, r q z.2)) (fun z => mulLeftCommMapDiv (hr q hq z.2)) n
    rw [f, f, im, im, map_zero, h n e]

end CanonicalHeights.P.ContDiffPosOutBoundedContinuousData

open CanonicalHeights CanonicalHeights.P.ContDiffPosOutBoundedContinuousData Set in
theorem CanonicalHeights.P.cardEqLinearMap (canonicalHeights_6 : CanonicalHeights.FactorialAckCondition) (mod : CanonicalHeights.CharZeroCardCondition) (proveClosedDistanceConstraints : CanonicalHeights.ValuationSubringCondition_2) (canonicalHeights_27 : CanonicalHeights.FiniteDimensionalFinrankCondition_4) (matrixInProof_26 : CanonicalHeights.MatrixLogAddSubgroupCondition) (subgroupInProof_5 : CanonicalHeights.AddSubgroupRowCondition) (cardMemIdeal : CanonicalHeights.CutOutInWeightRowCondition) (overSpec : CanonicalHeights.FiniteDimensionalFinrankCondition) : CanonicalHeights.FinrankSubringCondition := by
  intro ι T D _ _ _ k R β x ξ τ M s Z S t U singleMembership hZImpl smImpl hU polynomialMvPolynomial b hb _
  have := M.fd
  obtain ⟨L, G, E, starIdentitySubEqAddNeg, -⟩ := mod ι T D k R β x ξ τ M
  have addPos := (proveClosedDistanceConstraints ι T x L E.expIdentity).2 k E.subalgebraInProof_26
  have pMemIdeal : ∀ a ∈ AddSubgroup.closure S, subringMvPolynomial_3 k (x a) := fun a m => by
    induction m using AddSubgroup.closure_induction with
    | mem a m => exact (smImpl.2.2.1 a m).1
    | zero => exact starIdentitySubEqAddNeg
    | add a c _ _ p q => exact (addPos a c p q).1
    | neg a _ p => rw [← zero_sub]; exact (addPos 0 a starIdentitySubEqAddNeg p).2
  obtain ⟨L', isUnitComap⟩ := (matrixInProof_26 ι T x L s E.expIdentity).1
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : AddSubgroup (T × T), (Δ : Set (T × T)) = ringHomEqSupport (AddSubgroup.closure S) 0 :=
    ⟨(AddSubgroup.closure S).map ((AddMonoidHom.id T).prod (.id T)), image_congr fun a _ => Prod.ext rfl (add_zero a).symm⟩
  choose H h1 h2 h3 using fun e => subgroupInProof_5 (ι × ι) (T × T) (matrixLog x s) L' Δ e isUnitComap
  have m0 : ∀ e, (0, b) ∈ H e := fun e => h2 e fun p z => hb _ p fun a m => z a (h1 e (hΔ.ge m))
  have DerivationMvPowerSeriesCondition : 2 ≤ Z := (Nat.succ_le_succ Module.finrank_pos).trans hZImpl
  have key : ∀ l c, l.Prime → l ≤ (4 * (Z * 2 ^ (R + 1)) ^ mapDomainEqDegree 3 R + β + 2) ^ 2 ^ Fintype.card ι → l • c = 0 → (0, c) ∈ H ((Z * l ^ (R + 1)) ^ mapDomainEqDegree 3 R) → c = 0 :=
    fun l c pl le z m => by
      have a1 := canonicalHeights_6.2.1 4 R
      have a2 := canonicalHeights_6.1 4 5 R R (Nat.le_succ 4) le_rfl
      have a3 := canonicalHeights_6.1 3 4 R R (Nat.le_succ 3) le_rfl
      have a4Impl : 2 ≤ mapDomainEqDegree 4 R := ((by decide : 2 ≤ 65536).trans (Nat.le_add_left _ R)).trans a1
      have ackBound_2 : 2 ^ R ≤ mapDomainEqDegree 5 R := ((Nat.pow_le_pow_left a4Impl R).trans (Nat.pow_le_pow_right (two_pos.trans_le a4Impl) ((Nat.le_add_right R _).trans a1))).trans
        (up a4Impl (canonicalHeights_6.2.2.1 4 R _ le_rfl))
      have ackBound_3 := ackBound DerivationMvPowerSeriesCondition M.le.1 (((Nat.add_le_add_left (by decide : 9 ≤ 65536) R).trans a1).trans a2) (a3.trans a2) a2 ackBound_2
        (up (a4Impl.trans a2) (canonicalHeights_6.2.2.1 5 R _ le_rfl)) le
      refine ContDiffPosOutBoundedContinuousData.ackMembership canonicalHeights_27 overSpec M E.expIdentity.ne singleMembership hZImpl smImpl pMemIdeal polynomialMvPolynomial pl z (le_trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg smImpl.1 zero_le_one)) hU) fun n e => ?_
      · rw [← Nat.cast_pow, ← Nat.cast_pow]
        exact Nat.cast_le.2 ackBound_3
      · have f := h3 _ _ m n e
        rw [hΔ, show (· + ((0 : T), c)) '' ringHomEqSupport (AddSubgroup.closure S) 0 = ringHomEqSupport (AddSubgroup.closure S) c from
          (image_image _ _ _).trans (image_congr fun a _ => Prod.ext (add_zero a) (congrArg (· + c) (add_zero a)))] at f
        exact f
  have hk : ∀ A : AddSubgroup (T × T), ∃ K : AddSubgroup T, ∀ c, c ∈ K ↔ (0, c) ∈ A := fun A => ⟨A.comap (AddMonoidHom.inr T T), fun _ => Iff.rfl⟩
  generalize mapDomainEqDegree 3 R = t3Impl at key
  obtain ⟨K, hK⟩ := hk (H ((Z * 2 ^ (R + 1)) ^ t3Impl))
  have toXInProof : rowInProof_2 (4 * (Z * 2 ^ (R + 1)) ^ t3Impl) x K ⊆ K := fun c m => (hK c).2 (h2 _ fun p z => by
    obtain ⟨p', e⟩ := freeAlgebraLePow s (x 0) _ p
    exact (e (x c)).trans ((map_eq_zero s).2 (m p' fun a u => (map_eq_zero s).1 ((e (x a)).symm.trans (z (0, a) ((hK a).1 u))))))
  have submoduleZMod_8 := singleMembership.1 K (fun c m => toXInProof (m _)) fun c m z => key 2 c Nat.prime_two
    ((Nat.le_add_left 2 _).trans (Nat.le_self_pow (pow_ne_zero _ two_ne_zero) _)) z ((hK c).1 m)
  by_contra b0Impl
  obtain ⟨l, n, pl, le, z, nz⟩ := adjoinMembership_2 (cardMemIdeal ι T x β _ K E.expIdentity.ne M.inj M.cut toXInProof submoduleZMod_8) ((hK b).2 (m0 _)) b0Impl
  refine nz (key l _ pl le z ?_)
  have := nsmul_mem (m0 ((Z * l ^ (R + 1)) ^ t3Impl)) n
  rwa [Prod.smul_mk, smul_zero] at this
