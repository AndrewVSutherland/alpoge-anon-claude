import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
import P.EffectiveAbelianVarieties.CanonicalHeightBasics.AckBound
set_option autoImplicit false

open CanonicalHeights Matrix in
theorem CanonicalHeights.P.canonicalHeights_22 (canonicalHeights_6 : CanonicalHeights.FactorialAckCondition) (hk : CanonicalHeights.YPairCondition) (logLeNatAbs : CanonicalHeights.LogCondition_5) (spanBound : CanonicalHeights.ValuationSubringVolumeCondition) : CanonicalHeights.ValuationSubringIsHomogeneous_3 := by
  classical
  intro ι T D _ _ _ k R β x ξ τ M H ⟨u, r, F, G, hH, nz, hy⟩
  have c0 : 0 ≤ ht (co F G) := (hk _ _ (co F G) (co F G)).1
  refine ⟨c0.trans hH, fun m a => ?_⟩
  obtain ⟨Δ, hAevalGt, -, hΔ⟩ := spanBound ι ι (Fin r) R 4 β F G (by have := M.le.1; omega) nz
  obtain ⟨o, n, t, n0, nR, h1, h2⟩ := M.tor.heiImpl
  have l1 : n ≤ mapDomainEqDegree 2 R := nR.trans ((Nat.le_add_right _ _).trans (canonicalHeights_6.2.1 2 R))
  have l2Impl : mapDomainEqDegree 2 R ≤ mapDomainEqDegree 3 R := canonicalHeights_6.1 2 3 R R (by omega) le_rfl
  generalize mapDomainEqDegree 2 R = N at hΔ l1 l2Impl
  generalize mapDomainEqDegree 3 R = N' at l2Impl ⊢
  obtain ⟨l, hl⟩ : ∃ l, u (Pi.single o 1) l ≠ 0 := Function.ne_iff.1 ((LinearEquiv.map_ne_zero_iff u).2 fun e => by simpa using congrFun e o)
  have coeffEqZero : co F G ≠ 0 := fun e => one_ne_zero (congrFun e none)
  refine MatrixZModCondition_4.ackBound n0 l1 l2Impl c0 hH (logLeNatAbs _ _ _ _ (co F G) (co F G) (Δ * (n * u (Pi.single o 1) l) ^ 3) 3 N (n ^ 3 * N)
    (mul_ne_zero hAevalGt (pow_ne_zero 3 (mul_ne_zero (Nat.cast_ne_zero.2 n0.ne') hl))) coeffEqZero coeffEqZero (mul_pos (pow_pos n0 3) (n0.trans_le l1)) fun v => ?_)
  have m0 : ∀ {α : Type} (y : α → Q), 0 ≤ dNotMemAdjoin v y := fun y => Real.iSup_nonneg fun _ => v.nonneg _
  have finsuppStrictBound : ∀ C, 0 ≤ wt v C := fun C => by unfold wt; split_ifs <;> positivity
  have submoduleInProof_24 : 0 ≤ wt v N * dNotMemAdjoin v (co F G) ^ N := mul_nonneg (finsuppStrictBound N) (pow_nonneg (m0 _) N)
  have k1Impl := MatrixZModCondition_4.fixedFieldMemIcc (fun b => dNotMemAdjoin v (u (ξ b))) (v Δ) _ (fun _ => m0 _) (v.nonneg Δ) submoduleInProof_24
    (fun b => ((M.tor.fin b).image fun y => dNotMemAdjoin v (u y)).subset (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩)) fun b => by
      by_cases e : u (ξ b) = 0
      · have : dNotMemAdjoin v (u (ξ b)) = 0 := by rw [e]; simp [dNotMemAdjoin]
        show v Δ * dNotMemAdjoin v (u (ξ b)) ^ 4 ≤ _
        rw [this, zero_pow (by norm_num),     mul_zero]
        exact mul_nonneg submoduleInProof_24 (m0 _)
      · have := (hΔ v).2 _ e (hy b).1
        rwa [(hy b).2] at this
  have w1Impl : wt v (n ^ 3 * N) = wt v n ^ 3 * wt v N := by unfold wt; split_ifs <;> simp
  have c1 : 1 ≤ dNotMemAdjoin v (co F G) := Finite.le_ciSup_of_le none (map_one v).ge
  have uniformPointsIffValuationSubring : 0 ≤ wt v n ^ 3 * (wt v N * dNotMemAdjoin v (co F G) ^ N) := mul_nonneg (pow_nonneg (finsuppStrictBound n) 3) submoduleInProof_24
  rw [w1Impl, mul_assoc (wt v n ^ 3)]
  refine le_trans (MatrixZModCondition_4.degBoundInProof v _ _ _ uniformPointsIffValuationSubring fun p => ?_) (le_mul_of_one_le_right uniformPointsIffValuationSubring c1)
  obtain ⟨b, isOfFinOrderInProof_8, isPrimitiveRoot_16, e⟩ := h1 (a p.1) p.2
  obtain ⟨ζ, hζ, e1, e2⟩ := h2 b
  show _ * v (ξ (a p.1) p.2) ^ 3 ≤ _
  rw [e, map_mul v isOfFinOrderInProof_8, MatrixZModCondition_4.pNeNatDegree v isPrimitiveRoot_16, one_mul]
  have := MatrixZModCondition_4.ackMembership v n0 u o l (fun j => ξ (b + t j)) ζ (ξ b o) Δ _ hζ e1 e2 fun j => k1Impl (b + t j)
  first | exact this | (unfold wt; convert this)
