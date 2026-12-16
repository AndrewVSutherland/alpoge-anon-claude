import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ToSubringDiagonal
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.TwoValMulTheory
open Matrix PureShimura.L Decompositions IsLocalRing Polynomial
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open PadicFrobenius (matrixInProof_24)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {Λ : LtImpl l} {ν : Fin l → ℤ} {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : matrixInProof_24 p ε K F)
variable (H) in
def ddImpl (m : ℕ → Fin l → ℤ) (a : Fin n) : F[X] := ∏ i ∈ Finset.range ε, (X - C (zzImpl E i).1) ^ (1 + H.wt a ⬝ᵥ m i).toNat
theorem evalMemCard (P : E.W[X]) : P.eval₂ (subtypeRange E) E.v ∈ E.O.toSubring := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem ((E.int _).2 (P.coeff i).2) (pow_mem (isUnitMemMaximalIdeal E.isDiscreteValuationRingNeTop.2.1).mem i)
variable {k ϱ realInProof_38 : FlipCondition n F} {w : diagonalFMembershipDiagonal l} {m : ℕ → Fin l → ℤ} (e : ϱ * realInProof_38 = 1) (hw : ProjectiveVarietiesCondition H w (realInProof_38 * ϱ.map E.τ))
  (γ : TopSubringTopEquivLeftInvEqRightData H E.W.toSubring) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (hk : k ∈ G H Λ E.O.toSubring) (hLamBound_3 : ϱ = H.finrankEqSubmodule ν E.v * k)
  (m1 : ∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) (prodEqMul : m ε = m 0) (maxLeMaxRightMap : ∀ i a, |H.wt a ⬝ᵥ m i| ≤ 1)
  (modelInProof : ∀ a, H.wt a ∈ Λ → H.wt a ⬝ᵥ ∑ i ∈ Finset.range ε, m i = 0) (hp : 2 * ε < p)
include e hw γ hν hk hLamBound_3 m1 prodEqMul maxLeMaxRightMap modelInProof hp
theorem diagonalMemSubring : ϱ.map C * diagonal (ddImpl H E m) * realInProof_38.map C ∈ subringInProof_86 (mapRingHom (subtypeRange E)).range := by
  have triImpl : ∀ i a, H.wt a ⬝ᵥ m i = -1 ∨ H.wt a ⬝ᵥ m i = 0 ∨ H.wt a ⬝ᵥ m i = 1 := fun i a => by
    have := abs_le.1 (maxLeMaxRightMap i a)
    omega
  have cs : ∀ c ∈ (subtypeRange E).range, ∀ y, cjImpl e y ∈ subringInProof_86 (subtypeRange E).range → cjImpl e (c • y) ∈ subringInProof_86 (subtypeRange E).range := fun c a y b => by
    convert leAntisymmSubmoduleSystemEq a b using 1
    show ϱ * _ * realInProof_38 = c • (ϱ * _ * realInProof_38)
    rw [diagonal_smul, mul_smul_comm, smul_mul_assoc]
  have N := sumIdentity_59 ((subringInProof_86 (subtypeRange E).range).comap (cjImpl e))
    (fun (s : Fin ε × Fin 2) a => if s.2.1 < (1 + H.wt a ⬝ᵥ m s.1).toNat then (zzImpl E s.1).1 else 0) (fun j => by
      convert (add_mem (cs _ (aMemSubtypeRange E (a := ∑ i ∈ Finset.range ε, (zzImpl E i).1 ^ (j + 1)) (r := 0) (by
        simp only [map_sum, map_pow, addIdentity_562]
        exact toAdditiveInProof (fun i => (zzImpl E i).1 ^ (j + 1)) (by rw [overSpecPowSuccEq_2])) (by
          rw [zpow_zero, Units.val_one, mul_one]
          exact sum_mem fun i _ => pow_mem (mul_mem (pow_mem (zModMemSubring E) i).1 (isUnitMemMaximalIdeal E.isDiscreteValuationRingNeTop.2.1).mem) _) (toAffinePoint_6 E)) 1
        (map_one (cjImpl e) ▸ one_mem _)) (rangeMemSubring E e hw γ hν hk hLamBound_3 m1 prodEqMul j) : _ + _ ∈ (subringInProof_86 (subtypeRange E).range).comap (cjImpl e)) using 1
      funext a
      simp only [Finset.sum_apply, Pi.pow_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_range, Pi.add_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rcases triImpl i a with h | h | h <;> simp [h]) fun N inlInr_2 submoduleMatrix y h => by
    obtain ⟨c, hc⟩ := (isRelPrimeBind E (N := N) (Nat.coprime_of_lt_prime inlInr_2.ne' (by
      simp only [Fintype.card_prod, Fintype.card_fin] at submoduleMatrix; omega) E.isDiscreteValuationRingNeTop.2.2.2.2.1).symm).exists_left_inv
    have := cs _ ⟨c, rfl⟩ _ h
    rwa [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul F, smul_smul, ← map_natCast (subtypeRange E), ← map_mul,
      show (c * N : E.W) = 1 from hc, map_one, one_smul] at this
  obtain ⟨δ, d1, d2⟩ : ∃ δ : Fin n → ℕ, (∀ a, (δ a : ℤ) = ε - H.wt a ⬝ᵥ ∑ i ∈ Finset.range ε, m i) ∧ ∀ a j,
      (∏ s : Fin ε × Fin 2, (X - C fun a => if s.2.1 < (1 + H.wt a ⬝ᵥ m s.1).toNat then (zzImpl E s.1).1 else 0)).coeff (j + δ a) a =
        (ddImpl H E m a).coeff j := by
    refine ⟨fun a => ∑ i ∈ Finset.range ε, (1 - H.wt a ⬝ᵥ m i).toNat, fun a => ?_, fun a j => ?_⟩
    · rw [Nat.cast_sum, dotProduct_sum, Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (maxLeMaxRightMap i a)).2)]
      simp
    refine (coeff_map (Pi.evalRingHom (fun _ => F) a) _).symm.trans (Eq.trans (congrArg (coeff · _) ?_) (coeff_X_pow_mul _ _ _))
    rw [ddImpl, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Polynomial.map_prod, Fintype.prod_prod_type,
      Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ => by rcases triImpl i a with h | h | h <;> simp [h, sq, mul_comm]
  refine subringIff_6.2 fun a b => (lifts_iff_coeff_lifts _).2 fun j => ?_
  convert subringIff_6.1 (N (j + δ a)) a b using 1
  show _ ↔ (ϱ * _ * realInProof_38) a b ∈ Set.range (subtypeRange E)
  rw [Matrix.mul_apply, Matrix.mul_apply, finset_sum_coeff]
  refine iff_of_eq (congrArg (· ∈ _) (Finset.sum_congr rfl fun c _ => ?_))
  rw [mul_diagonal, mul_diagonal, map_apply, map_apply, coeff_mul_C, coeff_C_mul]
  obtain z | z := eq_or_ne (ϱ a c) 0
  · simp only [z, zero_mul]
  rw [← d2, show δ a = δ c from Int.natCast_inj.1 (by
    rw [d1, d1, sub_right_inj, ← sub_eq_zero, ← sub_dotProduct]
    exact (subalgebraIff.1 (by_contra fun f => z (gMemSubmodule (hLamBound_3 ▸ mul_mem (Decompositions.gMembership (subringMembership_5 _ _))
      (diffHj le_top (gMembership_10 hk fun i a => subalgebraIff.2 ⟨a, modelInProof i a⟩))) a c f))).2)]
theorem subgroupEquivEval : ∃ t ∈ G H Λ (⊤ : Subring K), t.map E.ι = ϱ * logBound_4 H (sumIffAeval E m) * realInProof_38 ∧ ∃ k₀ ∈ G H Λ E.W.toSubring,
    t * k₀ * H.finrankEqSubmodule (-m 0) E.ϖ ∈ G H Λ E.W.toSubring ∧ ∃ y ∈ G H Λ E.O.toSubring, submonoidEnd_2 E.O.toSubring E.v y (k₀.map E.ι) ∧
      realInProof_38 * y ∈ submoduleInProof_7 H F (addSubgroupLam (m 0)) := by
  have finiteIndexInProof_23 := (equivFinInProof E γ).d.toTwoFamGenSymData
  have hLeRflIdentity_6 : TopSubringTopEquivLeftInvEqRightData H E.W := γ
  have two := (hLeRflIdentity_6.map C).d.two
  have r1 : ϱ ∈ G H Λ ⊤ := hLamBound_3 ▸ mul_mem (Decompositions.gMembership (subringMembership_5 _ _)) (diffHj le_top hk)
  have r2 : realInProof_38 ∈ G H Λ ⊤ := (mulEqOne finiteIndexInProof_23 r1).elim fun _ h => left_inv_eq_right_inv (mul_eq_one_comm.1 h.2) e ▸ h.1
  obtain ⟨t, ht⟩ := totalDegreeIffEval E (matrixMapMulGt E e hw (f := fun v => (subMemSubmodule (sumIffAeval E m) v).1) fun v => by
    rw [rangeIdentity_81, rangeIdentity_81, ← shift (fun i => (-zzImpl E i) ^ (w v ⬝ᵥ m i)) (by rw [prodEqMul, overSpecPowSuccEq_2])]
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, Units.val_neg, map_neg, addIdentity_562, m1])
  replace ht : t.map E.ι = ϱ * logBound_4 H (sumIffAeval E m) * realInProof_38 := ht
  have t1 := subStrictBound (dotProductInProof E γ) E.ι (ht ▸ mul_mem (mul_mem r1 (Decompositions.gMembership (logBoundMemSubring _))) r2)
  obtain ⟨y, y1Impl, y2⟩ : ∃ y ∈ U H E.O.toSubring Λ, realInProof_38 * y ∈ submoduleInProof_7 H F (addSubgroupLam (m 0)) := by
    obtain ⟨ρ, a, b, -⟩ := γ.d.hasFDerivAtIdentity.refine (m 0)
    obtain ⟨u, u1, s, s1, k, k1Impl, rfl⟩ := (toSubringInProof_2 E γ).d.matrixEqSubmodule (fun i c _ => a i c) r2
    obtain ⟨k', k2Impl, k3⟩ := mulEqOne finiteIndexInProof_23 k1Impl
    obtain ⟨y, y1Impl, s', s2, rfl⟩ := mulIdentity_611 k2Impl
    obtain ⟨s'', s3Impl, s4Impl⟩ := Decompositions.mulEqOne_12 s2
    refine ⟨y, y1Impl, ?_⟩
    rw [← mul_one y, ← s4Impl, ← mul_assoc y, mul_assoc, ← mul_assoc k, k3, one_mul]
    exact (mul_mem (mul_mem (finiteIndexInProof_23.submoduleBound_7 (fun i _ c => b i c.2) u1) (submoduleBound_15 _ s1)) (submoduleBound_15 _ s3Impl)).2
  obtain ⟨κ, k1Impl, rfl⟩ := monotoneLe (M := (U H ⊤ Λ).map ((eval₂RingHom (subtypeRange E) E.v.1).mapMatrix : FlipCondition n E.W[X] →+* FlipCondition n F))
    (fun i a b c d => by
      obtain ⟨P, rfl⟩ := ((E.iso c).2.2 d).2.2
      exact ⟨_, Decompositions.submonoidSubsetClosureMem_2 a b trivial, mapMatrixIdentity_3 _ two i P⟩) y1Impl
  have mvPolynomialInProof := supLeMaxBoundMem (E.W.subtype.comp (evalRingHom 0)) two (A' := E.W.toSubring) (fun a _ => (eval 0 a).2) (leSupRightGMembershipLe k1Impl)
  refine ⟨t, t1, ht, _, mvPolynomialInProof, γ.d.int (mul_mem (mul_mem t1 (diffHj le_top mvPolynomialInProof)) (Decompositions.gMembership (subringMembership_5 _ _))) fun a b => ?_, _, leSupRightGMembershipLe y1Impl,
    subringIff_6.2 fun a b => ?_, y2⟩
  swap
  · convert evalMemCard E (κ a b).divX using 1
    have := congrArg (eval₂ (subtypeRange E) E.v.1) (X_mul_divX_add (κ a b))
    rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, coeff_zero_eq_eval_zero] at this
    exact (Units.inv_mul_eq_iff_eq_mul _).2 (eq_sub_of_add_eq this).symm
  have ev : ∀ (c : F) (M : FlipCondition n F), (M.map C).map (evalRingHom c) = M := fun c M => Matrix.ext fun _ _ => eval_C
  have natDegreeBound := finsuppStrictBound ((equivFinInProof E γ).map C).d.toTwoFamGenSymData (mul_mem (supLeMaxBoundMem C finiteIndexInProof_23.two (fun _ _ => trivial) r2)
    (leSupRightGMembershipLe (topMembership_2 (mapRingHom (subtypeRange E)) two k1Impl))) (maxLeMaxRightMap 0) (v := E.v.1) fun i j f => dvd_iff_isRoot.2 (by
      refine Eq.trans ?_ (y2 i j fun z => f.not_ge (by rw [← sub_nonneg, ← sub_dotProduct]; exact z))
      refine (existsNeZeroInjective (Matrix.map_mul (f := evalRingHom E.v.1)) i j).trans (existsNeZeroInjective (congrArg₂ _ (ev _ _) ?_) i j)
      exact Matrix.ext fun _ _ => eval_map _ _)
  obtain ⟨P, hP⟩ := subringIff_6.1 (mul_mem (diagonalMemSubring E e hw γ hν hk hLamBound_3 m1 prodEqMul maxLeMaxRightMap modelInProof hp)
    (subringIff_6 (M := κ.map (mapRingHom (subtypeRange E))).2 fun i j => ⟨_, rfl⟩)) a b
  obtain ⟨c, hc⟩ := powDvdEval_4 E (P := P) (j := (1 + H.wt b ⬝ᵥ m 0).toNat) (by
    rw [show P.map _ = _ from hP, mul_assoc, Matrix.mul_apply]
    refine Finset.dvd_sum fun c _ => ?_
    rw [mul_diagonal, mul_assoc]
    refine Dvd.dvd.mul_left (dvd_trans ?_ (mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 E.isDiscreteValuationRingNeTop.2.2.2.2.2)) (natDegreeBound c b))) _
    rw [overSpecPowSuccEq, ← pow_add]
    exact pow_dvd_pow _ (by omega))
  have p0 : ∏ i ∈ Finset.range ε, -(zzImpl E i).1 = -p := by
    simpa [eval_prod, E.isDiscreteValuationRingNeTop.2.2.2.2.2.ne'] using congrArg (eval 0) (powEqRange E).symm
  have f : E.ι (P.eval 0).1 = -p * E.ι ((t * κ.map (E.W.subtype.comp (evalRingHom 0))) a b) := by
    refine (eval_zero_map (subtypeRange E) P).symm.trans ((congrArg (eval 0) hP).trans (existsNeZeroInjective (g := Matrix.map _ (evalRingHom 0))
      (g' := -(p : F) • Matrix.map _ E.ι) ?_ a b))
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ev, ev, ht, diagonal_map (map_zero _), logBound_4,
      ← smul_mul_assoc, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    refine congrArg₂ (fun d M => ϱ * diagonal d * realInProof_38 * M) (funext fun i => ?_) (Matrix.ext fun _ _ => eval_zero_map _ _)
    rw [Pi.smul_apply, ← p0, rangeIdentity_81, ddImpl, map_prod, Units.coe_prod, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, coe_evalRingHom, eval_sub, eval_X, eval_C, zero_sub, ← zpow_natCast,
      Int.toNat_of_nonneg (by have := abs_le.1 (maxLeMaxRightMap j i); omega), Units.val_zpow_eq_zpow_val, Units.val_neg,
      zpow_one_add₀ (neg_ne_zero.2 (zzImpl E j).ne_zero)]
  rw [← map_natCast E.ι, ← map_neg, ← map_mul, E.ι.injective.eq_iff, hc] at f
  replace f : (p : K) ^ (1 + H.wt b ⬝ᵥ m 0).toNat * c.1 = -(p : K) * _ := f
  rw [← E.isDiscreteValuationRingNeTop.2.2.1, ← zpow_natCast, Int.toNat_of_nonneg (by have := abs_le.1 (maxLeMaxRightMap 0 b); omega), zpow_one_add₀ E.ϖ.ne_zero, mul_assoc,
    neg_mul_comm, mul_right_inj' E.ϖ.ne_zero, ← neg_eq_iff_eq_neg] at f
  rw [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, mul_diagonal, ← f, dotProduct_neg, Units.val_zpow_eq_zpow_val, _root_.zpow_neg, neg_mul, mul_right_comm,
    mul_inv_cancel₀ (zpow_ne_zero _ E.ϖ.ne_zero), one_mul]
  exact neg_mem c.2
end PureShimura.ChevalleyGroups.TwoValMulTheory
