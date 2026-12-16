import P.PadicFrobeniusMethod.FrobeniusEigenvalues.MulVecInjectiveCoeCompRingHomApply
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubSmulEqNegOfAddEqZeroRight
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.A
open Matrix Finset Polynomial PureShimura.L Module NumberField H IntermediateField
variable {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℝ}
theorem addIff_52 (k : ℕ) : PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 k) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (K : ℕ) => ∀ S : Finset ℂ, S.card ≤ k → ∃ w : ℂ → ℤ, (∀ b, w b ∈ I K) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b = c ↔ w a + w b = w c :=
  ⟨8 ^ 4 ^ k, PureShimuraBounds.EvalMatrixSingleCondition.iccIffAdd k⟩
theorem idealSpanIdentity_18 (wr : CharZeroCastCondition) (D : Dt) : PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 D) (PureShimuraBounds.Y.mvPolynomialInProof_3 2) PureShimuraBounds.Y.subringInProof_5 fun c => ∀ 𝔱 x π, DetTopCondition_2 D 𝔱 x → diagonalFMembership 𝔱 π → ∃ h E, CastCharZeroIntegerData D.L c h E ∧ E 0 = idealSpan_3 ℂ π := by
  classical
  refine (addIff_52 (D.n + 1)).instMaxInProof fun c hc 𝔱 x π mt ⟨p1, p2, p3Impl⟩ => ?_
  obtain ⟨t, m, l⟩ := (wr D 𝔱 x mt).2
  have differentiableOnIdentity : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a u b v => (mt.2 b).1 v a u
  have s := minpolySeparable_4 (connectedComponentIn_subset _ _ mt.1.1) (mulIdentity_32 mt.1.2.2 fun a u => differentiableOnIdentity a u _ m)
  have pc := congrArg (idealSpan_3 ℂ) (p3Impl _ m)
  have ackBound_6 := idealSpanEqAlgebraMap (L := D.L) ℂ (zeroLocusGt t)
  have hU := differentiableOnIdentity _ m
  generalize ad D.L ℚ (zeroLocusGt t) = A at s l pc ackBound_6 hU
  have h := (aevalEqZeroOfDvdAevalEqZeroMinpoly s).mono (insert_erase_subset 0 _)
  have tendstoGtAtTop : ∀ b ∈ (cardEqNatDegree A).erase 0, ∃ v ≠ 0, idealSpan_3 ℂ A *ᵥ v = b • v := fun b u => idealSpanIdentity_3 (mem_of_mem_erase u)
  have c1 := pred_card_le_card_erase (s := cardEqNatDegree A) (a := 0)
  have c0 := (card_erase_le (a := 0)).trans (cardLeN_2 (A := A))
  have n0 := notMem_erase 0 (cardEqNatDegree A)
  rw [← cardEqMinpoly_3 s] at l
  generalize (cardEqNatDegree A).erase 0 = T at h tendstoGtAtTop c1 c0 n0
  obtain ⟨w, elimInr_31, hw⟩ := hc (insert 0 T) ((card_insert_le _ _).trans (by omega))
  have z0 := mem_insert_self 0 T
  have finsuppStrictBound : w 0 = 0 := by simpa using (hw 0 z0 0 z0 0 z0).1 (add_zero _)
  have wi : ∀ a ∈ insert 0 T, ∀ b ∈ insert 0 T, w a = w b → a = b := fun a u b v e => by
    simpa using (hw a u 0 z0 b v).2 (by rw [finsuppStrictBound, add_zero, e])
  have le : ∀ b, idealSpan_3 ℂ A * degreeOfEqMinpoly (insert 0 T) A b = b • degreeOfEqMinpoly _ A b := fun b => mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, h.mulEqDiagonal_2, smul_mulVec])
  have R : ValuationSubringOverCondition (idealSpan_3 ℂ A) (insert 0 T) id (degreeOfEqMinpoly (insert 0 T) A) := ⟨fun _ _ => id, h.ackMembership, le, fun b => by
    have := ((commute_X (Lagrange.basis (insert 0 T) id b)).map (aeval (idealSpan_3 ℂ A))).eq
    rw [aeval_X] at this
    exact this.symm.trans (le b)⟩
  let V : M D.n ℚ → ℂ → Submodule ℂ (Fin D.n → ℂ) := fun g b => LinearMap.eqLocus (toLin' (idealSpan_3 ℂ g)) (b • LinearMap.id)
  have rangeIff_2 : ∀ g b v, v ∈ V g b ↔ idealSpan_3 ℂ g *ᵥ v = b • v := fun _ _ _ => Iff.rfl
  have tt : ∑ b ∈ insert 0 T, finrank ℂ (V A b) = D.n := Nat.cast_injective (R := ℂ) (by
    have := congrArg trace h.ackMembership
    rw [trace_sum, trace_one, Fintype.card_fin] at this
    rw [← this, Nat.cast_sum]
    exact sum_congr rfl fun b m => (LinearMap.IsProj.trace ⟨h.mulEqDiagonal_2 b, fun v => vIdentity_14 m⟩).symm.trans (trace_toLin'_eq _))
  have r1 : ∀ b ∈ T, 1 ≤ finrank ℂ (V A b) := fun b m =>
    let ⟨v, v0, e⟩ := tendstoGtAtTop b m; finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, e⟩, fun z => v0 (congrArg Subtype.val z)⟩
  have s1 := sum_le_sum r1
  have u1 : finrank ℚ 𝔱 ≤ finrank ℂ ↥(V A 0 ⊓ V π 1) := finrankBound_2 fun a m => ⟨(rangeIff_2 _ _ _).2 (by
    rw [idealSpanEqAlgebraMap_2, hU a m, zero_smul]; exact funext fun _ => map_zero _), (rangeIff_2 _ _ _).2 (by rw [idealSpanEqAlgebraMap_2, p2 a m, one_smul])⟩
  have primrecGtUnpair := Submodule.finrank_mono (inf_le_left (a := V A 0) (b := V π 1))
  have c2 := card_eq_sum_ones T
  rw [sum_insert n0] at tt
  have e0 : degreeOfEqMinpoly (insert 0 T) A 0 = idealSpan_3 ℂ π := by
    have := Submodule.eq_of_le_of_finrank_le (inf_le_left (a := V A 0) (b := V π 1)) (by omega)
    rw [map_mul, map_mul] at pc
    refine Eq.trans (mulVec_injective (funext fun v => ?_)) ((R.specIdentity_2 pc 0).trans (mulVec_injective (funext fun v => ?_)))
    · rw [← mulVec_mulVec, (rangeIff_2 _ _ _).1 (this.ge (h.mulEqDiagonal_2 0 v)).2, one_smul]
    · rw [← mulVec_mulVec, vIdentity_14 z0 (by rw [mulVec_mulVec, ← map_mul, show A * π = 0 from mulVec_injective (funext fun z => by
        rw [← mulVec_mulVec, hU _ (p1 z),  zero_mulVec]), map_zero, zero_mulVec, zero_smul])]
  obtain ⟨δ, d1⟩ : ∃ δ, ∀ b ∈ insert 0 T, δ * degreeOfEqMinpoly (insert 0 T) A b = (w b : ℂ) • degreeOfEqMinpoly (insert 0 T) A b :=
    ⟨∑ b ∈ insert 0 T, (w b : ℂ) • degreeOfEqMinpoly _ A b, fun b u => by
      rw [sum_mul, sum_eq_single_of_mem b u fun a _ z => by rw [smul_mul_assoc, R.sumIdentity_114 z, smul_zero], smul_mul_assoc, R.traceLeCard]⟩
  have d2 := R.specIdentity_2 (κ := δ) (R.ext fun b u => by rw [mul_assoc, mul_assoc, le, d1 b u, mul_smul_comm, mul_smul_comm, le, d1 b u, smul_comm])
  have d3 : ∀ b ∈ insert 0 T, ∀ v, idealSpan_3 ℂ A *ᵥ v = b • v → δ *ᵥ v = (w b : ℂ) • v := fun b u v e => by
    rw [← vIdentity_14 u e, mulVec_mulVec, d1 b u, smul_mulVec]
  obtain ⟨y, rfl⟩ := existsIsUnitTraceLinearMap D.mem (δ := δ) (h.ext (f := matrixInProof_14 D.L ℂ ∘ₗ toLin' δ)
    (f' := (LinearMap.mulLeft ℂ δ - LinearMap.mulRight ℂ δ) ∘ₗ matrixInProof_14 D.L ℂ) fun a measureInProof_2 u euImpl => mulVec_injective (funext (h.ext
      (f := toLin' (ad D.L ℂ (δ *ᵥ u))) (f' := toLin' (δ * ad D.L ℂ u - ad D.L ℂ u * δ)) fun b submoduleInProof_8 v ev => by
        have e : idealSpan_3 ℂ A *ᵥ ad D.L ℂ u *ᵥ v = (a + b) • ad D.L ℂ u *ᵥ v := by
          rw [ackBound_6] at euImpl ev ⊢
          rw [arithmeticEqMvPolynomial, euImpl, ev, matrixMapSmulEq, smul_mulVec, mulVec_smul, add_smul]
        rw [toLin'_apply, toLin'_apply, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, d3 a measureInProof_2 u euImpl, d3 b submoduleInProof_8 v ev, matrixMapSmulEq, smul_mulVec,
          mulVec_smul]
        by_cases z : ad D.L ℂ u *ᵥ v = 0
        · simp [z]
        · rw [d3 _ (h.zModIff e z) _ e, ← (hw a measureInProof_2 b submoduleInProof_8 _ (h.zModIff e z)).1 rfl, Int.cast_add, add_smul, add_sub_cancel_right])))
  have fb : ∀ b ∈ insert 0 T, ∑ a ∈ insert 0 T with w a = w b, degreeOfEqMinpoly (insert 0 T) A a = degreeOfEqMinpoly _ A b := fun b u =>
    sum_eq_single_of_mem b (mem_filter.2 ⟨u, rfl⟩) fun a v z => absurd (wi a (mem_filter.1 v).1 b u (mem_filter.1 v).2) z
  have pairIdentity := (fb 0 z0).trans e0
  rw [finsuppStrictBound] at pairIdentity
  refine ⟨y, fun i => ∑ a ∈ insert 0 T with w a = i, degreeOfEqMinpoly (insert 0 T) A a, ⟨⟨Int.cast_injective,
    (sum_fiberwise_of_maps_to (fun b _ => elimInr_31 b) _).trans h.ackMembership, fun i => ?_, fun i => ?_⟩, fun i z => ?_, fun a => ?_⟩, pairIdentity⟩
  · rw [mul_sum, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ d1 a (mem_filter.1 v).1
  · rw [sum_mul, smul_sum]
    exact sum_congr rfl fun a v => (mem_filter.1 v).2 ▸ (d2 a).symm.trans (d1 a (mem_filter.1 v).1)
  · by_cases o : ∃ b ∈ insert 0 T, w b = i
    swap
    · rw [filter_false_of_mem fun b u e => o ⟨b, u, e⟩]
      simp
    obtain ⟨b, u, rfl⟩ := o
    have m := (mem_insert.1 u).resolve_left fun e => z (e ▸ finsuppStrictBound)
    obtain ⟨v, -, k⟩ := finrank_eq_one_iff'.1 ((sum_eq_sum_iff_of_le r1).1 (by omega) b m).symm
    choose r hr using fun a => k ⟨_, h.mulEqDiagonal_2 b (Pi.single a 1)⟩
    have : ∀ a a', degreeOfEqMinpoly (insert 0 T) A b a a' = r a' * v.1 a := fun a a' => by simpa using (congrFun (congrArg Subtype.val (hr a')) a).symm
    intro a a' b b'
    rw [fb _ u, this, this, this, this]
    ring
  · rw [pairIdentity, show (idealSpan_3 ℂ π)ᵀ a = algebraMap ℚ ℂ ∘ (π *ᵥ Pi.single a 1) by rw [mulVec_single_one]; rfl, ← idealSpanEqAlgebraMap, ← map_mul,
      show _ * π = 0 from mulVec_injective (funext fun z => by rw [← mulVec_mulVec, differentiableOnIdentity _ (p1 _) _ (p1 z), zero_mulVec]), map_zero]
end PureShimura.PadicFrobenius.A
