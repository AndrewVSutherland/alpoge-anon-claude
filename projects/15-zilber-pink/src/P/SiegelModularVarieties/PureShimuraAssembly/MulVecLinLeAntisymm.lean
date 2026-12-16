import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.RelAevalAllRelData
open Matrix PureShimura.L
variable {n : ℕ}

theorem castRingHomIdentity {Q : FlipCondition n ℝ} (hQ : Q.PosDef) (A : FlipCondition n ℤ) {β : FlipCondition n ℝ} (e : β = 1 + (3 : ℝ) • A.map (Int.cast : ℤ → ℝ))
    (W : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)) (hW : ∀ v ∈ W, β *ᵥ v ∈ W) (iso : ∀ u ∈ W, ∀ v ∈ W, (β *ᵥ u) ⬝ᵥ Q *ᵥ β *ᵥ v = u ⬝ᵥ Q *ᵥ v)
    (z : MatrixMvPolynomialCondition n ℤ) (hz : (fun i => (z i : ℝ)) ∈ W) : β *ᵥ (fun i => (z i : ℝ)) = fun i => (z i : ℝ) := by
  obtain ⟨B, hB⟩ : ∃ B, B = A.map (Int.cast : ℤ → ℝ) := ⟨_, rfl⟩
  rw [← hB] at e
  have e1 : ∀ v, β *ᵥ v = v + (3 : ℝ) • B *ᵥ v := fun v => by rw [e, add_mulVec, one_mulVec, smul_mulVec]
  have m1 : ∀ v ∈ W, B *ᵥ v ∈ W := fun v h => (W.smul_mem_iff three_ne_zero).1 ((W.add_mem_iff_right h).1 (e1 v ▸ hW v h))
  have mk : ∀ k, ∀ v ∈ W, B ^ k *ᵥ v ∈ W := fun k v h => by
    induction k with
    | zero => rwa [pow_zero, one_mulVec]
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact m1 _ ih
  have pos : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ v := fun v => hQ.posSemidef.dotProduct_mulVec_nonneg v
  have aMembership_2 : ∀ v, v ⬝ᵥ Q *ᵥ v = 0 → v = 0 := fun v h => by_contra fun ne => (hQ.dotProduct_mulVec_pos ne).ne' h
  have mulMemOfReal : ∀ v ∈ W, (B *ᵥ v) ⬝ᵥ Q *ᵥ B *ᵥ v ≤ 2⁻¹ * (v ⬝ᵥ Q *ᵥ v) := fun v h => by
    have a := iso v h v h
    have b := pos ((2 : ℝ) • v + (3 : ℝ) • B *ᵥ v)
    have c := pos v
    rw [e1] at a
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at a b
    linarith
  have nil : ∀ v ∈ W, B *ᵥ B *ᵥ v = 0 → B *ᵥ v = 0 := fun v h k => aMembership_2 _ (by
    have a := iso v h _ (m1 v h)
    rw [e1, e1, k, smul_zero, add_zero, add_dotProduct, smul_dotProduct, smul_eq_mul] at a
    linarith)
  have nil' : ∀ k, ∀ v ∈ W, B ^ k *ᵥ v = 0 → B *ᵥ v = 0 := fun k => by
    induction k with
    | zero => intro v _ h; rw [pow_zero, one_mulVec] at h; rw [h, mulVec_zero]
    | succ k ih => intro v h a; rw [pow_succ, ← mulVec_mulVec] at a; exact nil v h (ih _ (m1 v h) a)
  obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ v : MatrixMvPolynomialCondition n ℝ, 1 ≤ ‖v‖ → c ≤ v ⬝ᵥ Q *ᵥ v := by
    obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : MatrixMvPolynomialCondition n ℝ) 1).exists_forall_le' (f := fun v => v ⬝ᵥ Q *ᵥ v)
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn (a := 0)
      fun v hvImpl => hQ.dotProduct_mulVec_pos (ne_zero_of_mem_sphere one_ne_zero ⟨v, hvImpl⟩)
    refine ⟨c, c0, fun v hvImpl => ?_⟩
    have p := one_pos.trans_le hvImpl
    have := hc (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    have i1Impl := inv_le_one_of_one_le₀ hvImpl
    have i0 := (inv_pos.2 p).le
    exact this.trans ((mul_le_of_le_one_left (mul_nonneg i0 (pos v)) i1Impl).trans (mul_le_of_le_one_left (pos v) i1Impl))
  generalize hw : (fun i => (z i : ℝ)) = w at hz
  have aMemIntermediateField : ∀ k, (B ^ k *ᵥ w) ⬝ᵥ Q *ᵥ B ^ k *ᵥ w ≤ 2⁻¹ ^ k * (w ⬝ᵥ Q *ᵥ w + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
      exact (mulMemOfReal _ (mk k w hz)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have p1 : 0 < w ⬝ᵥ Q *ᵥ w + 1 := add_pos_of_nonneg_of_pos (pos w) one_pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos c0 p1) (show (2⁻¹ : ℝ) < 1 by norm_num)
  have lt := not_le.1 fun h => ((aMemIntermediateField k).trans_lt ((lt_div_iff₀ p1).1 hk)).not_ge (hc _ h)
  have ez : ∀ i, (B ^ k *ᵥ w) i = ((A ^ k *ᵥ z) i : ℤ) := fun i => by
    rw [hB, ← hw, show A.map (Int.cast : ℤ → ℝ) ^ k = (A ^ k).map (Int.castRingHom ℝ) from
      (map_pow (Int.castRingHom ℝ).mapMatrix A k).symm]
    exact ((Int.castRingHom ℝ).map_mulVec (A ^ k) z i).symm
  rw [e1, nil' k w hz (funext fun i => ?_), smul_zero, add_zero]
  have := (norm_le_pi_norm _ i).trans_lt lt
  rw [ez, Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at this
  rw [ez, this, Int.cast_zero, Pi.zero_apply]

theorem mulVecLinLeAntisymm (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) : F.C2Impl := by
  intro D U y β hβ t e
  obtain ⟨a, cg⟩ := ((lv D 3).1 β).1 hβ
  obtain ⟨n1, w1Impl, -, -, t1⟩ := mulVecLinArithmeticAction D D _ U y ((lv D 3).2 β a) t.1
  rw [TorCondition.matrixEqArithmeticAction, e] at w1Impl
  have toFunFinsupp : U.map (algebraMapIffMul β).mulVecLin = U :=
    le_antisymm (((dimInProof_2 D _ _).2 (t1 t)).2.2 U y t.1 w1Impl.ge) (((dimInProof_2 D U y).2 t).2.2 _ _ n1 w1Impl.le)
  refine ⟨toFunFinsupp, fun z hz => ?_⟩
  have hm : MvPolynomialIsHomogeneousCondition D.L (idealIdentity ℝ β) := idealIdentityIdentity_3 a
  have gi := idealIdentityIdentity (R := ℝ) β
  have arithmeticActionIdentity_9 : ∀ v, arithmeticAction β v = idealIdentity ℝ β *ᵥ v := fun _ => rfl
  have hW : ∀ v ∈ submoduleInProof_2 (D.cenImpl U), idealIdentity ℝ β *ᵥ v ∈ submoduleInProof_2 (D.cenImpl U) := fun v hvImpl => submoduleIff_4.2 fun x hx => by
    rw [← toFunFinsupp, submoduleIdentity_3] at hx
    obtain ⟨x', h', rfl⟩ := hx
    rw [mulVecLin_apply, TorCondition.matrixEqArithmeticAction, arithmeticActionIdentity_9, ← hm.colIdentity, submoduleIff_4.1 hvImpl x' h', mulVec_zero]
  have notBallCountable := (addBound_3 D U y t.1).2.2.2.1
  have d : idealIdentity ℝ β *ᵥ y - y ∈ submoduleInProof_2 U := (e.le ⟨y, TorCondition.yMemSubmoduleSubmodule t.1.1, rfl⟩).2
  have singleIdentity : ∀ v ∈ submoduleInProof_2 (D.cenImpl U), ad D.L ℝ (idealIdentity ℝ β *ᵥ y) *ᵥ v = ad D.L ℝ y *ᵥ v := fun v hvImpl => by
    rw [← sub_eq_zero, ← sub_mulVec, ← subIdentity, submoduleIff_4.1 hvImpl _ d]
  have etaleLam : ∀ v ∈ submoduleInProof_2 (D.cenImpl U), matrixInProof_21 D.L y *ᵥ idealIdentity ℝ β *ᵥ v = idealIdentity ℝ β *ᵥ matrixInProof_21 D.L y *ᵥ v := fun v hvImpl => by
    simp only [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul]
    rw [hm.colIdentity, hm.colIdentity, singleIdentity _ (hW v hvImpl), singleIdentity _ (TorCondition.submoduleMembership_21 notBallCountable (hW v hvImpl))]
  choose A hA using cg
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) z
  choose x hx using hb
  have ex : (fun i => (x i : ℝ)) = ((b : ℤ) : ℝ) • isAdicCompleteIdeal z := funext fun i => by
    have : ((x i : ℤ) : ℚ) = ((b : ℤ) : ℚ) * z i := (hx i).trans (zsmul_eq_mul _ _)
    show ((x i : ℤ) : ℝ) = ((b : ℤ) : ℝ) * (z i : ℝ)
    exact_mod_cast this
  have k := castRingHomIdentity (TorCondition.posDefInProof t.1.1) (Matrix.of A) (β := idealIdentity ℝ β) (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℝ) (sub_eq_iff_eq_add'.1 (hA i j))
      simpa [Matrix.one_apply, apply_ite (Int.cast : ℤ → ℝ)] using this) _ hW (fun u _ v hvImpl => by
      rw [TorCondition.traceIdentity_2, TorCondition.traceIdentity_2, etaleLam v hvImpl, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, idealIdentityIdentity_4 a])
    x (ex ▸ Submodule.smul_mem _ _ (submoduleMembership hz))
  rw [ex, mulVec_smul, smul_right_inj (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)), ← arithmeticActionIdentity_9, ← TorCondition.matrixEqArithmeticAction, matrixIdentity_8] at k
  exact funext fun i => Rat.cast_injective (α := ℝ) (congrFun k i)

end PureShimura.RelAevalAllRelData
