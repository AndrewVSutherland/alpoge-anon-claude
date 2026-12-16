import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.SectionEvaluation.EqZeroOfMulEqSelfLeftMapModNat
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.AddSubgroupNatCastPos
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ExistsDotProduct
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SmulSndSmulFst
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixGtEval
import P.EffectiveAbelianVarieties.ComplexUniformization.AddSubgroupTor
set_option autoImplicit false

namespace CanonicalHeights.P.EqZeroOfMulEqSelfLeftMapModNatTheory
open ChartsAndUniformization Matrix
open ThetaCharacteristics.K (toLexInProof)
variable {n k : Type} [Fintype n] [DecidableEq n] [Field k] {r : ℕ} {e : ℚ → k} {θ : ZmultiplesCarrier n → k} (h : EvenSubmoduleCardZmultiplesData r e θ)
theorem primrecGtPair (b : toLexInProof n 4) : 4 • natDegreeEqEval b ∈ submoduleInProof_19 n := NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem (by norm_num) b
theorem valuationBound_7 : natDegreeEqEval (0 : toLexInProof n 4) = 0 := by ext <;> simp [natDegreeEqEval]
theorem submoduleInProof_50 (x : ZmultiplesCarrier n) : subIsSymm 0 x = 0 := by simp [subIsSymm]
include h
theorem ev {s t : ℚ} (z : ℤ) (q : s = t + 2 * z) : e s = e t := by rw [q, h.add, AddSubAssocZsmulOneTheory.mulEqOne_22 h, mul_one]
theorem arrGt (t : ℚ) : IsOfFinOrder (e t) := isOfFinOrder_iff_pow_eq_one.2 ⟨2 * t.den, Nat.mul_pos two_pos t.den_pos, by
  rw [← zpow_natCast, ← (NatCastPosMemZmultiplesIffTheory.mulEqPow_12 h _ t).1, ← AddSubAssocZsmulOneTheory.mulEqOne_22 h t.num, Int.cast_natCast, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num, Nat.cast_two]⟩
theorem shift {c : ZmultiplesCarrier n} (m : 4 • c ∈ submoduleInProof_19 n) (a : ZmultiplesCarrier n) (b : toLexInProof n 4) :
    subIffIdeal 4 e θ (a + c) b = e ((4 • c).1 ⬝ᵥ (4 • c).2 + subIsSymm (4 • a) (4 • c) + 2 * subIsSymm (natDegreeEqEval b) (4 • c)) * subIffIdeal 4 e θ a b := by
  unfold subIffIdeal
  rw [smul_add, add_right_comm (4 • a), h.mapsToIdentity _ _ m, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  refine congrArg (fun t => e t * θ (4 • a + natDegreeEqEval b)) ?_
  simp only [AddSubAssocZsmulOneTheory.smulSndEq, map_add, LinearMap.add_apply]
  ring
theorem prodIdentity_2 {a : ZmultiplesCarrier n} {N : ℕ} (u : N • a ∈ submoduleInProof_19 n) (m : ℕ) : subIffIdeal 4 e θ ((m + N) • a) = subIffIdeal 4 e θ (m • a) := funext fun b => by
  obtain ⟨z, hz⟩ := NatCastPosMemZmultiplesIffTheory.zIdentity_25 (NatCastPosMemZmultiplesIffTheory.zModIff.1 u).1 (NatCastPosMemZmultiplesIffTheory.zModIff.1 u).2
  obtain ⟨y, hy⟩ := NatCastPosMemZmultiplesIffTheory.zIdentity_10 (primrecGtPair b) u
  have w := AddSubAssocZsmulOneTheory.dotProductCommEq_3 a a
  have q : (4 • N • a).1 ⬝ᵥ (4 • N • a).2 + subIsSymm (4 • m • a) (4 • N • a) + 2 * subIsSymm (natDegreeEqEval b) (4 • N • a) = 0 + 2 * (8 * z + y : ℤ) := by
    simp only [AddSubAssocZsmulOneTheory.smulSndEq, map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul] at hz hy ⊢
    push_cast
    linear_combination 16 * hz + 2 * hy + 8 * m * N * w
  rw [add_smul, shift h (nsmul_mem u 4), ev h _ q, AddSubAssocZsmulOneTheory.aevalIffSumAlgEquiv h, one_mul]
theorem arithmeticActionImpl {g : k → k} (idealIdentity : ∀ x y, g (x * y) = g x * g y) {N : ℕ} {U : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n} (A : ComplexTori.SubmoduleCondition_5 e θ g (32 * N) U)
    (f : ∀ a, 32 • a ∈ submoduleInProof_19 n → U a - a ∈ submoduleInProof_19 n) {a : ZmultiplesCarrier n} (u : N • a ∈ submoduleInProof_19 n) : g ∘ subIffIdeal 4 e θ a = subIffIdeal 4 e θ (U a) := funext fun b => by
  have pb : (32 * N) • natDegreeEqEval b ∈ submoduleInProof_19 n := NatCastPosMemZmultiplesIffTheory.up (Dvd.dvd.mul_right (by norm_num) N) (primrecGtPair b)
  have pa : (32 * N) • 4 • a ∈ submoduleInProof_19 n := by
    rw [smul_comm]
    exact nsmul_mem (NatCastPosMemZmultiplesIffTheory.up (dvd_mul_left N 32) u) 4
  have pc : (32 * N) • (4 • a + natDegreeEqEval b) ∈ submoduleInProof_19 n := by
    rw [smul_add]
    exact add_mem pa pb
  obtain ⟨l, m, q⟩ : ∃ l ∈ submoduleInProof_19 n, U (natDegreeEqEval b) = natDegreeEqEval b + 8 • l :=
    ⟨_, f ((8 : ℚ)⁻¹ • natDegreeEqEval b) (by rw [show 32 • (8 : ℚ)⁻¹ • natDegreeEqEval b = 4 • natDegreeEqEval b by module]; exact primrecGtPair b), by rw [map_smul]; module⟩
  obtain ⟨z, hz⟩ := NatCastPosMemZmultiplesIffTheory.zIdentity_25 (NatCastPosMemZmultiplesIffTheory.zModIff.1 m).1 (NatCastPosMemZmultiplesIffTheory.zModIff.1 m).2
  obtain ⟨y, hy⟩ := NatCastPosMemZmultiplesIffTheory.zIdentity_10 (primrecGtPair b) m
  have w := AddSubAssocZsmulOneTheory.dotProductCommEq_3 l (U a)
  rw [Function.comp_apply]
  unfold subIffIdeal
  rw [idealIdentity, (A.2 _ pb).2 _ pa, (A.2 _ pc).1, map_add U, map_nsmul U, q, ← add_assoc (4 • U a), h.mapsToIdentity _ _ (nsmul_mem m 8), ← mul_assoc, ← h.add]
  refine congrArg (· * θ (4 • U a + natDegreeEqEval b)) (ev h (32 * z + y) ?_)
  · simp only [AddSubAssocZsmulOneTheory.smulSndEq, map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul] at hy ⊢
    push_cast
    linear_combination 64 * hz + 2 * hy + 32 * w
theorem charPIsLocalRing [CharZero k] {i : toLexInProof n 4} (i0 : i ≠ 0) : ∑ j : toLexInProof n 4, e (2 * subIsSymm (natDegreeEqEval i) (4 • natDegreeEqEval j)) = 0 := by
  obtain ⟨j, q⟩ : ∃ j : toLexInProof n 4, e (2 * subIsSymm (natDegreeEqEval i) (4 • natDegreeEqEval j)) ≠ 1 := by
    by_contra! q
    have d := fun x => inlIdentity_2 (natDegreeEqEval i).1 (natDegreeEqEval i).2 x (f := fun c y => ((c y : ℕ) : ℚ) / (4 : ℕ)) fun _ _ => rfl
    refine i0 (Prod.ext (funext fun x => not_not.1 fun m => mulMemOfReal h.add h.one m ?_) (funext fun x => not_not.1 fun m => mulMemOfReal h.add h.one m ?_))
    · exact (congrArg e ((d x).1.trans (cardLeIntermediateField _)).symm).trans (q (0, Pi.single x 1))
    · have a : e (-((i.2 x : ℕ) / 2)) = 1 := (congrArg e ((d x).2.trans (congrArg Neg.neg (cardLeIntermediateField _))).symm).trans (q (Pi.single x 1, 0))
      rw [← mul_one (e _), ← a, ← h.add, add_neg_cancel, AddSubAssocZsmulOneTheory.aevalIffSumAlgEquiv h, a]
  refine sumEqZero_4 (χ := fun j : toLexInProof n 4 => e (2 * subIsSymm (natDegreeEqEval i) (4 • natDegreeEqEval j))) (fun a b => ?_) q
  have m : natDegreeEqEval (a + b) - (natDegreeEqEval a + natDegreeEqEval b) ∈ submoduleInProof_19 n := NatCastPosMemZmultiplesIffTheory.zModIff.2 ⟨fun x => ofNatCond (a.1 x) (b.1 x), fun x => ofNatCond (a.2 x) (b.2 x)⟩
  obtain ⟨y, hy⟩ := NatCastPosMemZmultiplesIffTheory.zIdentity_10 (primrecGtPair i) m
  refine (ev h y ?_).trans (h.add _ _)
  · simp only [AddSubAssocZsmulOneTheory.smulSndEq, map_add, map_sub, map_nsmul, LinearMap.smul_apply] at hy ⊢
    linear_combination 2 * hy
end CanonicalHeights.P.EqZeroOfMulEqSelfLeftMapModNatTheory

open CanonicalHeights.P.EqZeroOfMulEqSelfLeftMapModNatTheory ChartsAndUniformization Matrix in
theorem CanonicalHeights.P.canonicalHeights_16 (pts : CanonicalHeights.FamIsAlgClosedCondition) : CanonicalHeights.SubringSubmoduleCondition_4 := by
  intro g e W c ε θ minpolyIdentity k lv
  have c0 : c ≠ 0 := fun z => minpolyIdentity.sg.valueNeZero_10 (m := 4) (by decide) (by norm_num) (existsEncArr 0) (funext fun b => by rw [ThetaConstants.lab_2.inlIdentityEqMul minpolyIdentity, z, zero_mul]; rfl)
  have h : EvenSubmoduleCardZmultiplesData 2 ε θ := EvenSubmoduleCardZmultiplesData.keyMvPolynomial e.injective (RingHom.id _) c0 (by simpa only [minpolyIdentity.ex, ← minpolyIdentity.polynomialMvPolynomial] using intermediateFieldGt_2 minpolyIdentity.sg two_ne_zero)
  refine ⟨⟨(pts g e W c ε θ minpolyIdentity).1, fun a => ?_, fun s a b => ?_, 0, _, fun j => natDegreeEqEval ((Fintype.equivFin (ThetaCharacteristics.K.toLexInProof (Fin g) 4)).symm j), Fintype.card_pos,
    by convert contDiffAtEqFderiv g, fun a i => ⟨a + (4 : ℚ)⁻¹ • natDegreeEqEval i, _, arrGt h (subIsSymm (natDegreeEqEval i) (4 • a)), ?_⟩, fun a => ?_⟩, fun s N U a _ A f u => arithmeticActionImpl h (map_mul s) A f u⟩
  · obtain ⟨N, n, u⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    exact EqZeroOfMulEqSelfLeftMapModNatTheory.fin n (prodIdentity_2 h u)
  · obtain ⟨N, n, u⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    obtain ⟨M, m, v⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap b
    obtain ⟨U, A, f, -⟩ := lv s (N * M) (mul_ne_zero n m)
    refine ⟨U.toAddMonoidHom, fun x y => arithmeticActionImpl h (map_mul s) A f ?_⟩
    rw [smul_add, smul_comm _ x, smul_comm _ y]
    exact add_mem (zsmul_mem (NatCastPosMemZmultiplesIffTheory.up (dvd_mul_right N M) u) x) (zsmul_mem (NatCastPosMemZmultiplesIffTheory.up (dvd_mul_left M N) v) y)
  · unfold subIffIdeal
    rw [valuationBound_7, show 4 • (a + (4 : ℚ)⁻¹ • natDegreeEqEval i) = 4 • a + natDegreeEqEval i by module, add_zero, submoduleInProof_50, AddSubAssocZsmulOneTheory.aevalIffSumAlgEquiv h, one_mul]
  · generalize (Fintype.equivFin (ThetaCharacteristics.K.toLexInProof (Fin g) 4)).symm = E
    have key : ∀ i, ∑ j, ε (-((4 • natDegreeEqEval (E j)).1 ⬝ᵥ (4 • natDegreeEqEval (E j)).2 + subIsSymm (4 • a) (4 • natDegreeEqEval (E j)))) * subIffIdeal 4 ε θ (a + natDegreeEqEval (E j)) i =
        (∑ j : ThetaCharacteristics.K.toLexInProof (Fin g) 4, ε (2 * subIsSymm (natDegreeEqEval i) (4 • natDegreeEqEval j))) * subIffIdeal 4 ε θ a i := fun i =>
      (Finset.sum_congr rfl fun j _ => by rw [shift h (primrecGtPair _), ← mul_assoc, ← h.add, neg_add_cancel_left]).trans
        ((E.sum_comp fun j => ε (2 * subIsSymm (natDegreeEqEval i) (4 • natDegreeEqEval j)) * subIffIdeal 4 ε θ a i).trans (Finset.sum_mul _ _ _).symm)
    refine ⟨_, fun j => arrGt h _, (key 0).trans ?_, fun i n => (key i).trans (by rw [charPIsLocalRing h n, zero_mul])⟩
    simp only [valuationBound_7, submoduleInProof_50, mul_zero, AddSubAssocZsmulOneTheory.aevalIffSumAlgEquiv h, Finset.sum_const, Finset.card_univ, nsmul_one]
