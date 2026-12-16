import P.MumfordTateHeights.ThetaValueBounds.SubalgebraCoreCondition

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds
open OptimalSubvarieties.ThetaGaloisOrbits (sInfAlg AlgImpl rtImpl isAlgClosedIsLocalRing FinrankIdentitySubringIdentity)
open ThetaFunctions (subringIdentity toSubmoduleInProof finrankIdentity subringInProof_7)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem iioIdentity (τ : Pt g) (x y : idealMvPowerSeries_2 g → ℝ) : valuationStrictBound_2 τ x y = subringInProof_7 (-J (Fin g) ℤ) x (MumfordTateBounds.intermediateFieldInProof_9 τ) y := by
  rw [valuationStrictBound_2, subringInProof_7, add_comm, subringIdentity, show (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = ThetaGaloisAction.matrixInProof_6 (-J (Fin g) ℤ) from rfl, map_neg, ThetaGaloisAction.matrixIdentity_122,
    neg_mulVec, dotProduct_neg, ThetaFunctions.eeImpl, ex, ofReal_div, ofReal_neg, ofReal_ofNat]
  rfl

theorem univIdentity_5 (M : ℕ) (τ : Pt g) (y : idealMvPowerSeries_2 g → ℝ) : ringHomBound M τ y = isAlgClosedIsLocalRing (-J (Fin g) ℤ) (MumfordTateBounds.intermediateFieldInProof_9 τ) M y := funext fun c => by
  rw [ringHomBound, iioIdentity, isAlgClosedIsLocalRing]
  congr 1

abbrev auxData {R : Type} (x : idealMvPowerSeries_2 g → R) (b n : Fin r → R) : idealMvPowerSeries_2 (g + r) → R := Sum.elim x (Sum.elim b n) ∘ (e3Impl g r).symm

theorem subringIdentityIdentity_20 (x x' : idealMvPowerSeries_2 g → ℤ) (b n b' n' : Fin r → ℤ) :
    auxData x b n ⬝ᵥ J _ ℤ *ᵥ auxData x' b' n' = x ⬝ᵥ J _ ℤ *ᵥ x' - b ⬝ᵥ n' + n ⬝ᵥ b' := by
  have : ∀ G (x y : idealMvPowerSeries_2 G → ℤ), x ⬝ᵥ J _ ℤ *ᵥ y = ∑ i, x (.inr i) * y (.inl i) - ∑ i, x (.inl i) * y (.inr i) := fun G x y => by
    simp [J, dotProduct, mulVec, one_apply, sub_eq_neg_add]
  rw [this, this]
  simp [e3Impl, dotProduct, Fin.sum_univ_add]
  ring

theorem subringIdentity_56 (b1Impl : B1Impl) (N : ℕ) (n : Fin r → ℤ) (T : Pt (g + r)) (hT : T ∈ detEqUniv g r) (j : ℤ) (x : idealMvPowerSeries_2 g → ℤ)
    (b : Fin r → ℤ) : (linearIndependentEqInl T fun i => ((auxData x b (j • -n) i : ℤ) : ℚ) / N) =
      subringInProof_7 (-J (Fin g) ℤ) (finrankIdentity N x) (MumfordTateBounds.intermediateFieldInProof_9 (rankLeMinpoly T)) (((j : ℝ) / N) • morGt T *ᵥ toSubmoduleInProof n) * (ex ((fun l => (j * n l / N : ℂ)) ⬝ᵥ
        ssImpl T *ᵥ (fun l => (j * n l / N : ℂ)) / 2) * ex (1 / (2 * N ^ 2 : ℕ)) ^ (j * n ⬝ᵥ b)) := by
  convert ((b1Impl g r).1 T hT).1 (fun i => x i / N) (fun i => b i / N) (fun l => j * n l / N) using 2
  · refine funext ((e3Impl g r).surjective.forall.2 ?_)
    rintro (i | i | i) <;> simp [neg_div]
  · rw [iioIdentity, ← mulVec_smul]
    congr 2 <;> ext i <;> simp [finrankIdentity, toSubmoduleInProof]
    ring
  · rw [← powIdentity_37, ← ThetaGaloisAction.addEqMul, dotProduct_add, add_div]
    congr 2
    · simp
    simp only [dotProduct, Finset.mul_sum, Finset.sum_div, Int.cast_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring

theorem existsInlInr_2 {U : matrixSymplecticGroup (g + r) ℤ} (row : ∀ j, U (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) (x b n) :
    ∃ x' b', U *ᵥ auxData x b n = auxData x' b' n :=
  ⟨fun i => (U *ᵥ auxData x b n) (e3Impl g r (.inl i)), fun i => (U *ᵥ auxData x b n) (e3Impl g r (.inr (.inl i))),
    funext ((e3Impl g r).surjective.forall.2 (by
      rintro (i | i | i)
      · simp
      · simp
      · exact (congrArg (· ⬝ᵥ _) (row i)).trans ((single_dotProduct _ _ _).trans (by simp [e3Impl]))))⟩

theorem coeffMembershipEqInl (U : matrixSymplecticGroup (g + r) ℤ) (a i) : (coeffMembership U *ᵥ a) i = (U *ᵥ auxData a 0 0) (e3Impl g r (.inl i)) := by
  rcases i with i | i <;> simp [coeffMembership, e3Impl, mulVec, dotProduct, Fin.sum_univ_add]

theorem addIdentity_674 (j : ℤ) (n : Fin r → ℤ) (x x' : idealMvPowerSeries_2 g → ℤ) (b b') :
    auxData (j • x' + x) (b + j • b') (j • -n) = auxData x b 0 + j • auxData x' b' (-n) :=
  funext ((e3Impl g r).surjective.forall.2 (by rintro (i | i | i) <;> simp [add_comm]))

theorem subringIdentity_26 (b1Impl : B1Impl) {σ} {T T' : Pt (g + r)} {u} (mk : SrcTgtPureClsData σ T T' u) {N : ℕ} (inlInr_2 : 0 < N) (n : Fin r → ℤ) :
    ∃ c, ∀ j : ℤ, ∃ s, ∀ a, σ (subringInProof_7 (-J (Fin g) ℤ) (finrankIdentity N a) (MumfordTateBounds.intermediateFieldInProof_9 (rankLeMinpoly T)) (((j : ℝ) / N) • morGt T *ᵥ toSubmoduleInProof n)) =
      s * subringInProof_7 (-J (Fin g) ℤ) (finrankIdentity N (coeffMembership (u (2 * N ^ 2)) *ᵥ a)) (MumfordTateBounds.intermediateFieldInProof_9 (rankLeMinpoly T')) (((j : ℝ) / N) • (morGt T' *ᵥ toSubmoduleInProof n + toSubmoduleInProof c)) := by
  obtain ⟨κ, -, h⟩ := mk.val
  replace h := h N _ (by positivity) dvd_rfl
  obtain ⟨k, -, hk⟩ := mk.mul (2 * N ^ 2) (by positivity)
  obtain ⟨m, hm⟩ := ThetaFunctions.matrixIff.1 hk
  have row := mk.row (2 * N ^ 2)
  have src := mk.src
  have tgt := mk.tgt
  generalize u (2 * N ^ 2) = U at h hm hk row ⊢
  have e0 := existsInlInr_2 row
  clear mk hk row
  obtain ⟨c, s, hc⟩ := e0 0 0 (-n)
  have subIsSymm := subringIdentity_56 (g := g) b1Impl N n
  refine ⟨c, fun j => ⟨?s, fun a => ?_⟩⟩
  swap
  obtain ⟨x, b, ha⟩ := e0 a 0 0
  obtain rfl : coeffMembership U *ᵥ a = x := funext fun i => (coeffMembershipEqInl U a i).trans (by simp [ha])
  have o := subringIdentityIdentity_20 (coeffMembership U *ᵥ a) c b 0 s (-n)
  rw [← ha, ← hc, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hm, add_mulVec, smul_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, subringIdentityIdentity_20] at o
  simp only [mulVec_zero, dotProduct_zero, zero_dotProduct, sub_zero, add_zero, smul_zero, zero_add, dotProduct_neg,
    smul_eq_mul] at o
  have l := addIdentity_674 (g := g) j n
  have := h (auxData (j • 0 + a) (0 + j • 0) (j • -n))
  have z := isPrimitiveRoot (n := 2 * N ^ 2) (by positivity)
  have e := congrFun (symIdentity_6 (E := -J (Fin g) ℤ) (finrankIdentity N (j • c)) (finrankIdentity N (coeffMembership U *ᵥ a)) (MumfordTateBounds.intermediateFieldInProof_9 (rankLeMinpoly T')))
    (((j : ℝ) / N) • morGt T' *ᵥ toSubmoduleInProof n)
  rw [subringInProof_7, ← finrankIdentityIdentity_3, MumfordTateBounds.subringIdentityEqExp, Pi.smul_apply, smul_eq_mul, show coeffMembership U *ᵥ a ⬝ᵥ (-J (Fin g) ℤ) *ᵥ j • c = j * n ⬝ᵥ b +
    (2 * N ^ 2 : ℕ) * -(j * auxData a 0 0 ⬝ᵥ m *ᵥ auxData 0 0 (-n)) by
      rw [neg_mulVec, mulVec_smul, dotProduct_neg, dotProduct_smul, dotProduct_comm n, smul_eq_mul]
      linear_combination j * o, zpow_add₀ (ThetaGaloisAction.valueNeZero _), _root_.zpow_mul _ (_ : ℕ), zpow_natCast, z.pow_eq_one,
    _root_.one_zpow, mul_one] at e
  rw [subIsSymm T src, l, mulVec_add, mulVec_smul, ha, hc, ← l, subIsSymm T' tgt, smul_zero, zero_add, map_mul,
    ← eq_div_iff ((map_ne_zero σ).2 (mul_ne_zero (ThetaGaloisAction.valueNeZero _) (zpow_ne_zero _ (ThetaGaloisAction.valueNeZero _)))), dotProduct_add n b,
    mul_add, zpow_add₀ (ThetaGaloisAction.valueNeZero _), mul_left_comm (ex _), ← mul_assoc (subringInProof_7 _ _ _ _), mul_comm (subringInProof_7 _ _ _ _), ← e,
    mul_right_comm, ← mul_assoc, ← div_mul_eq_mul_div] at this
  rw [this, smul_add, show ((j : ℝ) / N) • toSubmoduleInProof c = finrankIdentity N (j • c) from funext fun i => by simp [finrankIdentity, toSubmoduleInProof]; ring]

open IntermediateField in
theorem finiteDimensionalLeFinrank_3 (k : ThetaGaloisOrbits.snocLast) [FiniteDimensional ℚ k] {n : ℕ} (h : 0 < n) : ∃ k' : ThetaGaloisOrbits.snocLast, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    ex (1 / n) ∈ k' ∧ Module.finrank ℚ k' ≤ n * Module.finrank ℚ k := by
  have z := isPrimitiveRoot h
  have existsEqNegOfNatSmul : IsIntegral ℚ _ := (z.isIntegral h).tower_top
  have := adjoin.finiteDimensional existsEqNegOfNatSmul
  refine ⟨ℚ⟮ex (1 / n)⟯ ⊔ k, inferInstance, le_sup_right, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [adjoin.finrank existsEqNegOfNatSmul, ← Polynomial.cyclotomic_eq_minpoly_rat z h, Polynomial.natDegree_cyclotomic]
  exact Nat.totient_le _

theorem vMemSubgroup : CoreConditionSpanInsertCondition_2 := by
  intro ⟨f, _, _, matrixIdentity_5, _, b, overSpec⟩ g
  have d := frameSubmonoid f
  obtain ⟨M₀, p, h⟩ := dvdMulRightDvdMulLeftGt (f.frameInProof_26 g 1 one_pos) (subalgebraCoreCondition f.frameInProof_26 f.frameInProof_58 f.frameInProof_37 f.hL2 d g)
  refine ⟨M₀, p, fun M hM matrixInProof_35 => ?_⟩
  obtain ⟨⟨-, 𝒯, B⟩, g2⟩ := h (M ^ 2) (by positivity) (matrixInProof_35.pow two_ne_zero)
  obtain ⟨⟨modelInProof, -⟩, g1⟩ := h M hM matrixInProof_35
  obtain ⟨C, univPiFinset⟩ := T.univPiFinset f.hL2 d (ThetaFunctions.pairEqBase ThetaFunctions.finBasisUniv) g _ _ 𝒯 B (by positivity)
  refine ⟨8 * (M ^ 2) ^ 2 * C, fun τ k hk => ?_⟩
  have := hk.2.1
  obtain ⟨k₀, _, le, hz, d0⟩ := finiteDimensionalLeFinrank_3 k (n := 8 * (M ^ 2) ^ 2) (by positivity)
  obtain ⟨k₁, h1, d1⟩ := univPiFinset τ k₀ {τ} inferInstance (by exact_mod_cast hz) fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk fun a ha => hσ a (le ha)
    exact ⟨τ, u, 1, mk, Finset.mem_singleton.2 (((f.hL2 g).1 _ _).trans ((congrArg (castToBlocks · τ) ThetaFunctions.matrixEqOne_5).trans
      ((f.hL2 g).2.2.1 τ).1))⟩
  have := h1.2.1
  refine ⟨k ⊔ k₁, inferInstance, le_sup_left, (IntermediateField.finrank_sup_le _ _).trans ((Nat.mul_le_mul_left _
    (d1.trans (Nat.mul_le_mul_right _ d0))).trans_eq (by simp; ring)), fun r v k' le hvImpl σ hσ N inlInr_2 n => ?_⟩
  obtain ⟨u₀, mk₀, u1⟩ := g2 τ k₁ σ h1 fun a ha => hσ a (le (le_sup_right (a := k) ha))
  obtain ⟨m1, e1, e2, -⟩ := (matrixIdentity_5.2.2.1 g r).2.1 τ hk.1 v 0 isSymm_zero
  obtain ⟨T', u, mk, e3Impl, e4, -⟩ := overSpec.1 g r σ _ τ u₀ m1 (e1.symm ▸ mk₀) 1 one_pos
  have H := fun N inlInr_2 n => subringIdentity_26 b.2.1 mk (N := N) inlInr_2 n
  simp only [e1, e2, e3Impl, e4] at H
  obtain ⟨hcoordEach, NumberFieldLamCondition, -⟩ := b.1 g M hM (Dvd.dvd.trans ⟨2, rfl⟩ modelInProof) τ hk.1
  have : ∀ j, ∃ l : idealMvPowerSeries_2 g → ℤ, (morGt T')ᵀ j = vᵀ j + toSubmoduleInProof l := fun j => by
    obtain ⟨c, h⟩ := H M hM (Pi.single j 1)
    obtain ⟨s, h⟩ := h M
    have e : ∀ v : OptimalSubvarieties.subringInProof_9 g r ℝ, v *ᵥ toSubmoduleInProof (Pi.single j 1) = vᵀ j := fun v => funext fun i => by
      simp [mulVec, dotProduct, toSubmoduleInProof, Pi.single_apply]
    rw [e, e, Int.cast_natCast, div_self (by positivity), one_smul, one_smul] at h
    replace h : ∀ a, σ (ringHomBound M τ (vᵀ j) a) = s * ringHomBound M τ ((morGt T')ᵀ j + toSubmoduleInProof c) a := fun a => by
      obtain ⟨m, hm⟩ := ThetaFunctions.matrixIff.1 u1
      rw [univIdentity_5, univIdentity_5, isAlgClosedIsLocalRing, isAlgClosedIsLocalRing, h, transcendentalResidueField ((d g).2 τ hk.1).1 hM]
      ext i
      rw [hm, add_mulVec, smul_mulVec, one_mulVec, ThetaFunctions.polynomialIdentity, ThetaFunctions.polynomialIdentity, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
    obtain ⟨a, n0⟩ := Function.ne_iff.1 (hcoordEach (vᵀ j))
    have n1 := (map_ne_zero σ).2 n0
    obtain ⟨l, hl⟩ := NumberFieldLamCondition ((morGt T')ᵀ j + toSubmoduleInProof c) (vᵀ j) ⟨s * ringHomBound M τ (vᵀ j) a / σ (ringHomBound M τ (vᵀ j) a),
      div_ne_zero (mul_ne_zero (left_ne_zero_of_mul (h a ▸ n1)) n0) n1, funext fun i => by
        have := hσ _ (hvImpl j i a)
        rw [← univIdentity_5, map_div₀, h i, div_eq_div_iff n1 n0] at this
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -this⟩
    exact ⟨-(c + M • l), funext fun i => by rw [hl]; simp [toSubmoduleInProof]⟩
  choose l hl using this
  obtain ⟨c, h⟩ := H N inlInr_2 n
  refine ⟨_, (of l)ᵀ *ᵥ n + c, ?_, fun a b => by
    simpa only [OptimalSubvarieties.eeImpl, ThetaFunctions.eeImpl, ofReal_div, ofReal_ofNat] using (continuousLinearMapInProof f.frameInProof_19 f.frameInProof_35 d g σ τ u₀ N mk₀ inlInr_2).1.2 a b⟩
  convert h using 7
  ext i
  simp [mulVec, dotProduct, toSubmoduleInProof, show ∀ j, morGt T' i j = v i j + l j i from fun j => congrFun (hl j) i, add_mul,
    Finset.sum_add_distrib, add_assoc]

end OptimalSubvarieties.ThetaValueBounds
