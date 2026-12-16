import P.SiegelModularVarieties.TangentSpaceHeights.ExistsNumberFieldMvPolynomial

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.ThetaHeightBounds
open SiegelModularVarieties OptimalSubvarieties SiegelModularVarieties.IntegralClosureBounds
open SiegelOptimalBounds (ContainsSpecialLinearImpl iteratedTower E Le)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast ht logDiscr_2 submoduleInProof_3)
open OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition

section
variable {γ γ' ν Φ F : Type} [Fintype γ] [Fintype γ'] [Fintype ν] [Fintype Φ] [Field F] {X Y Y' : ℕ} {κ : γ → F} {x : ν → F}
theorem submoduleBound_103 {κ' : γ' → F} (l : Y ≤ Y') (hκ : Set.range κ ⊆ Set.range κ') : submoduleInProof_86 Y' κ' x ≤ submoduleInProof_86 Y κ x :=
  fun _ h => submoduleMembership_81 h l hκ id
omit [Fintype γ] [Fintype γ'] [Field F] in
theorem pderivGt (κ : γ → F) (η : γ' → F) : Set.range κ ⊆ Set.range (Sum.elim κ η) := fun _ ⟨i, e⟩ => ⟨.inl i, e⟩
omit [Fintype γ] [Fintype γ'] [Field F] in
theorem rangeInclusion (κ : γ → F) (η : γ' → F) : Set.range η ⊆ Set.range (Sum.elim κ η) := fun _ ⟨i, e⟩ => ⟨.inr i, e⟩
theorem finrankIdentity_109 [CharZero F] {y : Φ → F} (h : mvPolynomialInProof_2 X Y (Sum.elim κ (Sum.elim x y)))
    (inj : ∀ φ, Sum.elim (0 : ν → F) φ ∈ submoduleInProof_86 (iteratedTower 4 X) κ (Sum.elim x y) → φ = 0) :
    Module.finrank F (submoduleInProof_86 (iteratedTower 4 X) κ (Sum.elim x y)) = Module.finrank F (submoduleInProof_86 (iteratedTower 4 X) κ x) := by
  have r : ∀ v ∈ submoduleInProof_86 (iteratedTower 4 X) κ (Sum.elim x y), v ∘ .inl ∈ submoduleInProof_86 (iteratedTower 4 X) κ x := fun v h => by
    have := submoduleMembership_81 h le_rfl subset_rfl Sum.inl
    rwa [Sum.elim_comp_inl] at this
  let f : submoduleInProof_86 (iteratedTower 4 X) κ (Sum.elim x y) →ₗ[F] submoduleInProof_86 (iteratedTower 4 X) κ x :=
    ⟨⟨fun v => ⟨v.1 ∘ .inl, r _ v.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun v e => ?_, fun w => ?_⟩).finrank_eq
  · have e' : v.1 = Sum.elim (0 : ν → F) (v.1 ∘ .inr) := funext (Sum.rec (congrFun (congrArg Subtype.val e)) fun _ => rfl)
    exact Subtype.ext (e'.trans (by rw [inj (v.1 ∘ .inr) (by rw [← e']; exact v.2)]; exact Sum.elim_zero_zero))
  · obtain ⟨φ, a⟩ := h.elimMemSubmodule w.2
    exact ⟨⟨_, submoduleBound_103 h.le subset_rfl a⟩, rfl⟩
end

theorem logBound_15 {X K j K' : ℕ} {h S B : ℝ} (hX : ContainsSpecialLinearImpl X) (a : h ≤ iteratedTower K (iteratedTower j X) * S) (b : S ≤ iteratedTower 3 X * B) (constantZeroImpl : 0 ≤ B)
    (l : K + j + 4 ≤ K') : h ≤ iteratedTower K' X * B := by
  have : iteratedTower K (iteratedTower j X) * iteratedTower 3 X ≤ iteratedTower K' X := ((Le.mul (j := K + j + 3) (fun _ => (SiegelOptimalBounds.addIdentity_19 _ _ _).trans_le
    (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (by omega) X)) fun _ => SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (by omega) X) hX).trans (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe l X)
  refine (a.trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))).trans ?_
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) constantZeroImpl

theorem uEqZero_12 {g r M n : ℕ} {k : snocLast} {X α : Type} [Fintype X] {D : EncArrTopEncData g r M k X α} {W : Submodule k (D.expSymElim → k)}
    {d : Fin n → D.expSymElim → k} (hn : n = Module.finrank k W) (hd : ∀ i, d i ∈ W) (b : D.MvPolynomialMemEvalIsPrimeData d) {u} (hu : u ∈ W)
    (h0 : ∀ p, u (D.c₀, .inl p) = 0) : u = 0 := by
  obtain ⟨I, hI⟩ := b
  let f : W →ₗ[k] Fin n → k := ⟨⟨fun v j => D.submoduleInProof v (I j), fun _ _ => funext fun j => by
    simp [EncArrTopEncData.submoduleInProof, mul_add, Finset.sum_add_distrib]⟩, fun _ _ => funext fun j => by
      simp [EncArrTopEncData.submoduleInProof, Finset.mul_sum, mul_left_comm]⟩
  have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) (by rw [← hn, Module.finrank_fin_fun])).2
    fun w => ⟨∑ i, w i • ⟨d i, hd i⟩, funext fun j => by
      have : ∀ i, f ⟨d i, hd i⟩ j = (1 : Matrix _ _ k) j i := congrFun (congrFun hI j)
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, this]
      simp [Matrix.one_apply]⟩
  exact congrArg Subtype.val ((injective_iff_map_eq_zero f).1 this ⟨u, hu⟩ (funext fun j => by simp [f, EncArrTopEncData.submoduleInProof, h0]))

attribute [local irreducible] SiegelOptimalBounds.E SiegelOptimalBounds.iteratedTower in
theorem sMemEval (matrixInProof_17 : H.MvPolynomialContainsSpecialLinear_2 (iteratedTower 20)) (t0 : SubringMvPolynomialCondition_4) (i2Impl : SubringCardCondition_3) (t2 : SubringRangeCondition) (en : SubfieldAddSubmonoidCondition) (mulBoundInProof : ArtinLSeriesImpl) (constantCoeffEqAdd : AddSubgroupRowCondition) : SubringPullCondition := by
  intro g r M k _ X α _ _ _ _ D N _ ok _ t hW
  obtain ⟨p1, p2, -⟩ := logDiscrNonneg k hW
  have p3Impl : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have hN := ok.factorialBound
  have c0 := ok.card
  have c1 : Fintype.card D.Φ ≤ Fintype.card D.expSymElim :=
    Fintype.card_le_of_injective (Prod.map id .inr) (Function.injective_id.prodMap Sum.inr_injective)
  have c2 : Fintype.card (elimAddCases g r M) + Fintype.card X ≤ Fintype.card D.expSymElim :=
    Fintype.card_sum.ge.trans (Fintype.card_le_of_injective _ (Prod.mk_right_injective D.c₀))
  have c3Impl : Fintype.card (α ⊕ Option (Fin 4 × toLexInProof g M)) ≤ Fintype.card (α ⊕ CanonicalHeightsSubMembership g r M X) := Fintype.card_le_of_injective
    (Sum.map id fun j => .inl (none, true, j)) (Function.injective_id.sumMap fun _ _ e => by simpa using e)
  obtain ⟨n, hn⟩ : ∃ n, n = iteratedTower 9 N := ⟨_, rfl⟩
  have submoduleInProof_35 : N ≤ n := hn ▸ SiegelOptimalBounds.xBound 9 N
  have grImpl : ∀ {X : ℕ} {a b B : ℝ}, n ≤ X → a + (logDiscr_2 k + t + Module.finrank ℚ k) ≤ B → 0 ≤ B → b ≤ iteratedTower 9 N * B →
      a + b + (logDiscr_2 k + t + Module.finrank ℚ k) ≤ iteratedTower 3 X * B := fun {X a b B} l h1 h2 h3 => by
    have : ((1 + n : ℕ) : ℝ) ≤ iteratedTower 3 X := Nat.cast_le.2 ((show Le 3 X (1 + n) by with_reducible_and_instances repeat' first | exact .subInProof_2 le_rfl | exact .subInProof_2 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .mvPolynomialOfNat (by omega)) ((hN.mono submoduleInProof_35).mono l))
    rw [← hn] at h3
    push_cast at this
    nlinarith
  have key : ∀ ρ (γ : Type) [Fintype γ] (κ : γ → k) P, Set.range D.AlgebraicClosureMvPolynomialCarrier ⊆ Set.range κ → Fintype.card γ + ρ * (2 * N) ≤ n →
      n ≤ P → Module.finrank k (submoduleInProof_86 P κ D.x) < ρ →
      ht D.x ≤ iteratedTower (iteratedTower (99 * ρ) n) P * (ht κ + (logDiscr_2 k + t + Module.finrank ℚ k)) := by
    intro ρ
    induction ρ with
    | zero => exact fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ ρ ih =>
    intro γ _ κ P hκ hCommuteEqUnits instProperSpaceMatrix rk
    rw [Nat.succ_mul] at hCommuteEqUnits
    have sumLeMul := SiegelOptimalBounds.xBound (99 * ρ) n
    rw [mul_add 99, mul_one, add_comm _ 99, ← SiegelOptimalBounds.addIdentity_19]
    generalize iteratedTower (99 * ρ) n = a at ih sumLeMul ⊢
    generalize ρ * (2 * N) = m at ih hCommuteEqUnits
    have fin : ∀ (γ : Type) [Fintype γ] (κ : γ → k) P (W : Submodule k _) δ Δ φ₀, Set.range D.AlgebraicClosureMvPolynomialCarrier ⊆ Set.range κ →
        Set.range (D.submoduleInProof δ) ∪ Set.range (D.adjugateEqDet δ φ₀ D.c₀) ⊆ Set.range κ → Fintype.card γ + m + N ≤ n → n ≤ P →
        Module.finrank k W < ρ + 1 → submoduleInProof_86 P κ D.x ≤ W → δ ∈ W → δ ≠ 0 → D.Tn δ Δ →
        (∀ φ, Sum.elim δ φ ∈ submoduleInProof_86 P κ (Sum.elim D.x (D.rangeIdentity_3 δ)) → φ = φ₀) →
        ht D.x ≤ iteratedTower (a + 4 + 44 * 2 ^ n) P * (ht κ + (logDiscr_2 k + t + Module.finrank ℚ k)) := by
      intro γ _ κ P W δ Δ φ₀ h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl un
      have cc : Fintype.card (γ ⊕ D.expSymElim ⊕ D.Φ) ≤ n := by rw [Fintype.card_sum, Fintype.card_sum]; omega
      obtain ⟨X, x1, x2Impl, s⟩ := mulEqDiagonal (Sum.elim κ (Sum.elim D.x (D.rangeIdentity_3 δ))) 0 ((hN.mono submoduleInProof_35).mono h4) (cc.trans h4)
      have l := x1.trans (SiegelOptimalBounds.xBound 4 X)
      rcases ((submoduleBound_103 l subset_rfl).trans h6Impl).eq_or_lt with e | e
      · obtain ⟨φ, b⟩ := s.elimMemSubmodule (e.ge h7)
        obtain rfl := un φ (submoduleBound_103 l subset_rfl b)
        exact absurd (en _ _ _ k _ _ _ D N κ ok h1 X _ δ Δ φ (hn ▸ h4.trans x1) s h9Impl h2 b) h8Impl
      · have := Submodule.finrank_lt_finrank_of_lt e
        refine (ih γ κ _ h1 (by omega) (h4.trans l) (by omega)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
          (by linarith [ht0Impl κ]))
        rw [SiegelOptimalBounds.addIdentity_19, ← SiegelOptimalBounds.addIdentity_19 (a + 4)]
        exact SiegelOptimalBounds.succPowLePowRightLe _ (x2Impl.trans (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos cc)) P))
    obtain ⟨b, hb⟩ : ∃ b, b = (a + 4 + 44 * 2 ^ n + 8 + 99) * (2 ^ n + 1) := ⟨_, rfl⟩
    have differentiableOnIdentity : a + 4 + 44 * 2 ^ n + 8 + 99 ≤ b := hb ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have ofNatCond : Fintype.card (γ ⊕ D.expSymElim) ≤ n := by rw [Fintype.card_sum]; omega
    refine (existsNumberFieldMvPolynomial matrixInProof_17 hW (κ := κ) (x := D.x) id (K := b + 17) ((hN.mono submoduleInProof_35).mono instProperSpaceMatrix) ofNatCond instProperSpaceMatrix
      (fun v _ e => by simpa using e) fun X Y B x1 s fr hB => ?_).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2
        (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe ((show Le 99 a _ by rw [hb]; with_reducible_and_instances repeat' first | exact .subInProof_2 le_rfl | exact .subInProof_2 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .mvPolynomialOfNat (by omega)) ((hN.mono submoduleInProof_35).mono sumLeMul)) P)) (by linarith [ht0Impl κ]))
    have toExtInProof := instProperSpaceMatrix.trans x1
    have l := SiegelOptimalBounds.xBound 4 X
    have B1Impl : ht κ + 1 ≤ B := by linarith
    have constantZeroImpl : 0 ≤ B := by linarith [ht0Impl κ]
    replace rk := (Submodule.finrank_mono (submoduleBound_103 (x := D.x) (x1.trans l) (subset_refl (Set.range κ)))).trans_lt rk
    have matrixInProof_26 := t0 _ _ _ k _ _ _ D N κ ok hκ X Y (submoduleInProof_35.trans toExtInProof) s
    by_cases z : submoduleInProof_86 (iteratedTower 4 X) κ D.x = ⊥
    · refine ((logIdentitySumMapLe (Sum.elim κ D.x) Sum.inr_injective).trans (s.ht .inl fun v hvImpl e => ?_)).trans (mul_le_mul
        (Nat.cast_le.2 (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (by omega) X)) B1Impl (by linarith [ht0Impl (Sum.elim κ D.x ∘ .inl)]) (Nat.cast_nonneg _))
      have e' : v = Sum.elim (0 : γ → k) (v ∘ .inr) := funext (Sum.rec (congrFun e) fun _ => rfl)
      rw [e', show v ∘ .inr = 0 from z.le (submoduleMembership_22.2 (by rw [← e']; exact submoduleBound_17 s.le hvImpl))]
      exact Sum.elim_zero_zero
    rcases mulBoundInProof _ _ _ k _ _ _ D N κ ok hκ _ B z matrixInProof_26 fr B1Impl with ⟨δ, d1, d2, d3, mulLePow, valuationIdentity_8⟩ | ⟨q, d, d1, d2, d3, mulLePow⟩
    · obtain ⟨Δ, hΔ⟩ := matrixInProof_26 δ d1
      have z0 : (0 : k) ∈ Set.range (Sum.elim κ (D.rangeIdentity_3 δ)) := pderivGt _ _ (hκ ⟨.inr (some (2, D.c₀.1 none)), rfl⟩)
      refine logBound_15 s.factorialBound (fin _ (Sum.elim κ (D.rangeIdentity_3 δ)) _ _ δ Δ 0 (hκ.trans (pderivGt _ _)) (by
        rw [d3, mulLePow]; rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact z0) (by rw [Fintype.card_sum]; omega) (toExtInProof.trans l) rk
        (submoduleBound_103 le_rfl (pderivGt _ _)) d1 d2 hΔ fun φ h => funext fun j => ?_) (by rw [elimEqAdd_6]; exact grImpl toExtInProof hB constantZeroImpl valuationIdentity_8) constantZeroImpl (by omega)
      have := h _ ((subringInProof_67 (.inr (.inr j)) (.inl (.inr j))).mono (le_trans (by norm_num) (s.factorialBound.mapDomainEqDegree 4))) (by simp)
      rw [subEqEval_2, polynomialEqZero, polynomialEqZero] at this
      exact (sub_zero _).symm.trans this
    choose Δ hΔ using fun i => matrixInProof_26 _ (d2 i)
    have k2Impl := hκ.trans (pderivGt κ (D.submoduleInProof (d 0)))
    have inj : ∀ φ, Sum.elim (0 : D.expSymElim → k) φ ∈ submoduleInProof_86 (iteratedTower 9 (iteratedTower 4 X)) (Sum.elim κ (D.submoduleInProof (d 0))) (Sum.elim D.x (D.rangeIdentity_3 (d 0))) →
        φ = 0 := fun φ h => funext fun j => (mul_eq_zero.1 (congrFun (uEqZero_12 d1 d2 d3 (i2Impl _ _ _ k _ _ _ D N κ ok hκ _ _ _ _ _ φ
          ((submoduleInProof_35.trans toExtInProof).trans l) (by omega) (d2 0) (hΔ 0) (Set.union_subset (pderivGt _ _) (rangeInclusion _ _)) h) fun _ => rfl)
          (j.1, .inr j.2))).resolve_left fun e => Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (j.1.2 o))
            ((ok.x j.1 (.inr j.2)).symm.trans (congrArg Subtype.val e))
    rw [SiegelOptimalBounds.addIdentity_19] at inj
    have l2Impl := toExtInProof.trans (SiegelOptimalBounds.xBound (9 + 4) X)
    have cc : Fintype.card ((γ ⊕ elimAddCases g r M) ⊕ D.expSymElim ⊕ D.Φ) ≤ n := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]; omega
    refine logBound_15 s.factorialBound (existsNumberFieldMvPolynomial matrixInProof_17 hW (κ := Sum.elim κ (D.submoduleInProof (d 0))) (x := Sum.elim D.x (D.rangeIdentity_3 (d 0))) .inl
      (K := a + 4 + 44 * 2 ^ n + 8) (s.factorialBound.mapDomainEqDegree (9 + 4)) cc l2Impl
      (fun v hvImpl e => ?_) fun X' Y' B' y1Impl s' fr' hB' => ?_)
      (by rw [elimEqAdd_6]; exact grImpl toExtInProof hB constantZeroImpl mulLePow) constantZeroImpl (by omega)
    · have e' : v = Sum.elim (0 : γ ⊕ elimAddCases g r M → k) (Sum.elim (0 : D.expSymElim → k) (v ∘ .inr ∘ .inr)) :=
        funext (Sum.rec (fun i => congrFun e (.inl i)) (Sum.rec (fun i => congrFun e (.inr i)) fun _ => rfl))
      rw [e', inj (v ∘ .inr ∘ .inr) (submoduleMembership_22.2 (by rw [← e']; exact hvImpl)), Sum.elim_zero_zero, Sum.elim_zero_zero]
    have expLeNorm := y1Impl.trans (SiegelOptimalBounds.xBound 4 X')
    have le := submoduleBound_103 (x := D.x) ((SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (by norm_num : 4 ≤ 9 + 4) X).trans expLeNorm) (pderivGt κ (D.submoduleInProof (d 0)))
    have hElimIdentity_12 : 0 ≤ B' := by linarith [ht0Impl (Sum.elim κ (D.submoduleInProof (d 0)))]
    rcases le.eq_or_lt with e | e
    · choose φ hφ using fun i => s'.elimMemSubmodule (e.ge (d2 i))
      replace hφ := fun i => submoduleBound_103 s'.le subset_rfl (hφ i)
      obtain ⟨S, -, hS⟩ := t2 _ _ _ k _ _ _ D N _ ok k2Impl _ _ _ (hΔ 0) (rangeInclusion _ _) (submoduleBound_103 (hn ▸ l2Impl.trans expLeNorm) subset_rfl (hφ 0))
      have hγ := constantCoeffEqAdd _ _ _ k _ _ _ D N _ ok k2Impl _ B' q d φ (by
        rw [finrankIdentity_109 s' fun φ h => inj φ (submoduleBound_103 expLeNorm subset_rfl h), e, d1]) (fun i => ⟨hφ i, _, hΔ i⟩) d3 (rangeInclusion _ _)
        (fun c => funext fun χ => Subtype.ext ((hS c χ).trans (hS _ χ).symm)) fr' (by linarith)
      refine logBound_15 s'.factorialBound (fin _ (Sum.elim (Sum.elim κ (D.submoduleInProof (d 0))) (D.adjugateEqDet (d 0) (φ 0) D.c₀)) _ _ _ _ (φ 0)
        (k2Impl.trans (pderivGt _ _)) (Set.union_subset ((rangeInclusion _ _).trans (pderivGt _ _)) (rangeInclusion _ _))
        (by rw [Fintype.card_sum, Fintype.card_sum]; omega) (l2Impl.trans expLeNorm) rk ((submoduleBound_103 le_rfl (pderivGt _ _)).trans le) (d2 0)
        (fun e => by obtain ⟨I, hI⟩ := d3; simpa [e, EncArrTopEncData.submoduleInProof] using congrFun (congrFun hI 0) 0) (hΔ 0)
        fun ψ h => sub_eq_zero.1 (inj _ ?_)) (by rw [elimEqAdd_6]; exact grImpl (l2Impl.trans y1Impl) hB' hElimIdentity_12 hγ) hElimIdentity_12 le_rfl
      convert submoduleBound_103 expLeNorm subset_rfl (sub_mem (submoduleBound_103 le_rfl (pderivGt _ _) h) (hφ 0)) using 1
      exact funext (Sum.rec (fun _ => (sub_self _).symm) fun _ => rfl)
    · have := Submodule.finrank_lt_finrank_of_lt e
      exact logBound_15 s'.factorialBound (ih _ _ _ k2Impl (by rw [Fintype.card_sum]; omega) (l2Impl.trans expLeNorm) (by omega))
        (hB'.trans (le_mul_of_one_le_left hElimIdentity_12 (Nat.one_le_cast.2 (le_trans (by norm_num) (s'.factorialBound.mapDomainEqDegree 3))))) hElimIdentity_12 (by omega)
  have b : 65536 ≤ N := hN
  have b1Impl : Fintype.card (α ⊕ Option (Fin 4 × toLexInProof g M)) ≤ N := by omega
  have b2Impl : Fintype.card D.expSymElim + 1 ≤ N := by omega
  have b3Impl : iteratedTower (99 * (Fintype.card D.expSymElim + 1)) n ≤ E 2 N := by
    rw [hn, SiegelOptimalBounds.addIdentity_19]
    exact (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (by omega) N).trans (SiegelOptimalBounds.isHomogeneousEqMatrix hN (show Fintype.card D.expSymElim + 2 ≤ N by omega))
  refine (key (Fintype.card D.expSymElim + 1) _ D.AlgebraicClosureMvPolynomialCarrier n subset_rfl (((show Le 9 N _ from .add (.subInProof_2 b1Impl) (.mul (.subInProof_2 b2Impl)
    (.mul .ackBound (.subInProof_2 le_rfl)))) hN).trans hn.ge) le_rfl (Nat.lt_succ_of_le ((Submodule.finrank_le _).trans_eq
    (Module.finrank_fintype_fun_eq_card k)))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by linarith [ht0Impl D.AlgebraicClosureMvPolynomialCarrier]))
  exact ((SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe b3Impl n).trans (SiegelOptimalBounds.succPowLePowRightLe _ ((SiegelOptimalBounds.xBound _ n).trans b3Impl))).trans_eq (SiegelOptimalBounds.addIdentity_47 2 N).symm

end MixedSiegelBounds.ThetaHeightBounds
