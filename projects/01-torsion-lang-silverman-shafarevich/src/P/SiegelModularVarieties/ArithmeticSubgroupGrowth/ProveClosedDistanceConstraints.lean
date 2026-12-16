import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.FromBlocksIdentity
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.G
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem spanInsertMemSubmodule {Λ : Set (DerivationConstLinOrdCases g ℤ)} {y : DerivationConstLinOrdCases g ℤ} (h : y ∈ Λ) : spanInsert y ∈ submoduleInProof_67 Λ := Submodule.subset_span ⟨y, h, rfl⟩
theorem uMembership_2 {W : Type} [AddCommGroup W] [Module ℝ W] {Λ : Set (DerivationConstLinOrdCases g ℤ)} (f : DerivationConstLinOrdCases g ℝ →ₗ[ℝ] W) (U : Submodule ℝ W)
    (h : ∀ y ∈ Λ, f (spanInsert y) ∈ U) : ∀ y ∈ submoduleInProof_67 Λ, f y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem spanInsertMemSubmodule_2 {Λ Λ' : Set (DerivationConstLinOrdCases g ℤ)} {P Q : DerivationConstLinOrdCases g ℤ} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ') :
    ∀ y ∈ submoduleInProof_67 Λ, spanInsert P * y * spanInsert Q ∈ submoduleInProof_67 Λ' :=
  uMembership_2 (LinearMap.mulRight ℝ (spanInsert Q) ∘ₗ LinearMap.mulLeft ℝ (spanInsert P)) _ fun y hy => by
    have := spanInsertMemSubmodule (h y hy)
    rwa [spanInsertIdentity, spanInsertIdentity] at this
theorem traceEndIdentity (y z : DerivationConstLinOrdCases g ℤ) : ((traceEnd y z : ℤ) : ℝ) = traceEnd (spanInsert y) (spanInsert z) := by
  have hJImpl : ∀ i j, ((J (Fin g) ℤ i j : ℤ) : ℝ) = J (Fin g) ℝ i j := by
    rintro (i | i) (j | j) <;> simp [J, one_apply]
  have hW : spanInsert (kroneckerMapTraceEnd g ℤ) = kroneckerMapTraceEnd g ℝ := by ext p q; simp [spanInsert, kroneckerMapTraceEnd, kroneckerMap_apply, hJImpl]
  have e : traceEnd (spanInsert y) (spanInsert z) = (spanInsert (y * kroneckerMapTraceEnd g ℤ * zᵀ * kroneckerMapTraceEnd g ℤ)).trace := by
    rw [spanInsertIdentity, spanInsertIdentity, spanInsertIdentity, hW]; rfl
  rw [e]; simp [traceEnd, trace, spanInsert]
theorem traceLeCard_2 {n : Type} [Fintype n] {b : ℝ} {x : Matrix n n ℝ} (h : Bd b x) : |x.trace| ≤ Fintype.card n * b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun c _ => h c c).trans (by simp))
theorem ackBoundLeRfl : Bd 1 (kroneckerMapTraceEnd g ℝ) := by
  have h : Bd 1 (J (Fin g) ℝ) := by simpa using matrixMulApply_7 (g := g) matrixInProof_122
  exact xLePow (normMulLeMulLeMul h h) (by norm_num)

theorem idealIdentityCard : FamClosureCondition_2 := fun idealIdentity_2 t2 t3Impl g => by
  obtain ⟨-, -, t2⟩ := t2 g
  obtain ⟨_, -, t3Impl⟩ := t3Impl g
  set P : ℕ := Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) with hP
  obtain ⟨c, hc⟩ := powBoundInProof_26 ((P * P : ℕ) * 4 * ((P * P).factorial * ((P : ℝ) ^ 4 + 1) ^ (P * P))) (2 + 2 * (P * P))
  refine ⟨c, fun 𝔩 τ N v n x B hn hp hB hN hx li st => ?_⟩
  obtain ⟨H, hH, q1Impl, -⟩ := t2 τ hn.1
  obtain ⟨d0, d1, -⟩ := t3Impl 𝔩 τ N v hn hp
  let φ : Module.End ℝ (DerivationConstLinOrdCases g ℝ) := LinearMap.mulRight ℝ (spanInsert v) - LinearMap.mulLeft ℝ (spanInsert v)
  have hφ : ∀ y, φ y = y * spanInsert v - spanInsert v * y := fun _ => rfl
  have hφ' : ∀ y, φ (spanInsert y) = spanInsert (y * v - v * y) := fun y => by rw [spanInsertIdentity_3, spanInsertIdentity, spanInsertIdentity, hφ]
  have cm : Commute (Dd (ofRealIdentity τ) (ofRealIdentity τ)) φ := by
    ext1 y
    rw [mulIdentity_55] at d0
    simp only [Module.End.mul_apply, mulIdentity_55, hφ]
    linear_combination (norm := noncomm_ring) y * d0 - d0 * y
  have hs : submoduleInProof_67 (Set.range x) = Submodule.span ℝ (Set.range fun i => spanInsert (x i)) := by
    rw [submoduleInProof_67, ← Set.range_comp]; rfl
  let ContainsSpecialLinearPrimeCondition : Matrix (Fin n) (Fin n) ℤ := of fun i j => traceEnd (x i) (x j)
  let matrixInProof_960 : Matrix (Fin n) (Fin n) ℤ := of fun i j => traceEnd (x i * v - v * x i) (x j * v - v * x j)
  have := idealIdentity_2 _ (fromBlocksIdentity (kroneckerMapTraceEnd g ℝ) (kroneckerMapTraceEnd g ℝ)) (endInProof_6 (ofRealIdentity τ)) φ n (fun i => spanInsert (x i)) (4 * N ^ 2)
    ((Int.castRingHom ℝ).mapMatrix ContainsSpecialLinearPrimeCondition) ((Int.castRingHom ℝ).mapMatrix matrixInProof_960)
    (fun u w => (q1Impl u w).trans ((traceIdentity_15 (hIdentity_3 hH.inv.posSemidef) (hIdentity_3 hH.posSemidef) _ _).trans (q1Impl w u).symm))
    (fun u hu => (tracePos hH.inv hH hu).trans_eq (q1Impl u u).symm)
    ((Commute.one_left φ).add_left (((cm.pow_left 2).mul_left
      ((cm.pow_left 2).add_left (Commute.ofNat_left 16 φ))).smul_left _)) d1 li
    (fun i => by
      have m := spanInsertMemSubmodule (Set.mem_range_self (f := x) i)
      rw [← hs]
      simp only [endInProof_6, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, pow_two,
        Module.End.ofNat_apply, Module.End.one_apply]
      exact add_mem m (Submodule.smul_mem _ _ (st _ (st _ (add_mem (st _ (st _ m)) (nsmul_mem m _))))))
    (fun i j => ⟨traceEndIdentity _ _, by rw [hφ', hφ']; exact traceEndIdentity _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · refine Or.inl fun y hy => sub_eq_zero.1 ?_
    exact uMembership_2 φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) y hy
  have e : (((Int.castRingHom ℝ).mapMatrix ContainsSpecialLinearPrimeCondition).adjugate * (Int.castRingHom ℝ).mapMatrix matrixInProof_960).trace =
      ((ContainsSpecialLinearPrimeCondition.adjugate * matrixInProof_960).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e] at h1 h2
  refine Or.inr ⟨(ContainsSpecialLinearPrimeCondition.adjugate * matrixInProof_960).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn' : n ≤ P * P := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix ContainsSpecialLinearPrimeCondition i j| ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := fun i j => by
      have := traceLeCard_2 (cardInProof_3 (cardInProof_3 (cardInProof_3 (iffCast.2 (hx i)) ackBoundLeRfl) (normOneClassMatrix (iffCast.2 (hx j)))) ackBoundLeRfl)
      refine ((congrArg abs (traceEndIdentity (x i) (x j))).trans_le this).trans ?_
      rw [← hP]; nlinarith [sq_nonneg B]
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ 4 := by positivity
      nlinarith [mul_nonneg this (sq_nonneg B)]
    calc _ ≤ ((P * P : ℕ) : ℝ) * (4 * B ^ 2) * ((P * P).factorial * (((P : ℝ) ^ 4 + 1) * B ^ 2) ^ (P * P)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · refine Int.natCast_dvd.1 (Finset.dvd_sum fun i _ => matrixMulApply_2 _ (fun i j => ?_) i i)
    exact Finset.dvd_sum fun p _ => matrixMulApply (matrixMulApply (matrixMulApply (hl i) _) _) _ p p

theorem subEqZeroIsUnitEq (l1 : coefficientNormImpl) {τ τ' : Pt g} (h : τ ∈ pNeEval g) (h' : τ' ∈ pNeEval g) (e : ofRealIdentity τ * ofRealIdentity τ' = ofRealIdentity τ' * ofRealIdentity τ) :
    τ = τ' := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ h
  obtain ⟨b1Impl, -, b3Impl, -⟩ := (l1 g).1 τ' h'
  refine (l1 g).2.1 h h' (sub_eq_zero.1 ((a3.add b3Impl).isUnit.mul_left_cancel ?_))
  unfold matrixInProof_17
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * b1Impl - J (Fin g) ℝ * a1 + J (Fin g) ℝ * e

theorem proveClosedDistanceConstraints_2 : CoefficientNormCoreCondition := fun l1 l2Impl _ g => ⟨fun _ h _ h' => subEqZeroIsUnitEq l1 h h', fun G _ ρ 𝒯 F => by
  have proveClosedDistanceConstraints : ∀ {X : Type} [TopologicalSpace X] (f : (Bool → Pt g) → X) (C : Set X),
      ContinuousOn f {τ | ∀ j, τ j ∈ pNeEval g} → Set.MapsTo f 𝒯 C →
      ∀ τ ∈ closure 𝒯 ∩ {τ | ∀ j, τ j ∈ pNeEval g}, f τ ∈ closure C :=
    fun f C hf hm τ hτ => ((hf τ hτ.2).mono F.mem).mem_closure hτ.1 hm
  have cc : ∀ j, ContinuousOn (fun τ : Bool → Pt g => ofRealIdentity (τ j)) {τ | ∀ j, τ j ∈ pNeEval g} := fun j =>
    (l1 g).2.2.1.comp (continuous_apply j).continuousOn fun τ h => h j
  have caImpl : Continuous (kroneckerMapCast : matrixSymplecticGroup g ℝ → DerivationConstLinOrdCases g ℝ) := (matrixInProof_14 ℝ).continuous_of_finiteDimensional
  refine ⟨⟨fun τ h => h.2, fun γ τ h => ⟨?_, fun j => (toRIdentity l2Impl _ (h.2 j)).1⟩,
    F.conn.subset_closure (fun τ h => ⟨subset_closure h, F.mem τ h⟩) Set.inter_subset_left, F.four,
    fun i j Λ hΛ τ h τ' h' y hy => ?_, fun j => ?_⟩, fun i j Λ hΛ τ h y hy hD γ => ?_⟩
  · refine proveClosedDistanceConstraints (fun τ j => arithmeticActionImpl (ρ j γ).1 (τ j)) 𝒯 (continuousOn_pi.2 fun j => ?_) (F.adjoinLeSubmodule γ) τ h
    simp only [(l2Impl g).1]
    exact ((l2Impl g).2.2.2 _ ((l2Impl g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
  · obtain ⟨τ₁, h₁⟩ := closure_nonempty_iff.1 ⟨τ, h.1⟩
    have k : ∀ τ ∈ closure 𝒯 ∩ {τ | ∀ j, τ j ∈ pNeEval g},
        Dd (ofRealIdentity (τ j) - ofRealIdentity (τ₁ j)) (ofRealIdentity (τ i) - ofRealIdentity (τ₁ i)) y ∈ submoduleInProof_67 Λ := fun τ h => by
      have := proveClosedDistanceConstraints (fun τ => kroneckerMapCast (ofRealIdentity (τ j) - ofRealIdentity (τ₁ j)) * y - y * kroneckerMapCast (ofRealIdentity (τ i) - ofRealIdentity (τ₁ i))) (submoduleInProof_67 Λ)
        (((caImpl.comp_continuousOn ((cc j).sub continuousOn_const)).mul continuousOn_const).sub
          (continuousOn_const.mul (caImpl.comp_continuousOn ((cc i).sub continuousOn_const))))
        (fun τ h => F.key i j Λ hΛ τ h τ₁ h₁ y hy) τ h
      rwa [(submoduleInProof_67 Λ).closed_of_finiteDimensional.closure_eq] at this
    have := sub_mem (k τ h) (k τ' h')
    rwa [← LinearMap.sub_apply, ← subIdentity_12, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
  · obtain ⟨Z, h1, h2⟩ := F.split j
    refine ⟨Z, h1, fun U hU τ h x hx => ?_⟩
    have := proveClosedDistanceConstraints (fun τ => (ofRealIdentity (τ j) - Z) * x - x * (ofRealIdentity (τ j) - Z)) U
      ((((cc j).sub continuousOn_const).mul continuousOn_const).sub
        (continuousOn_const.mul ((cc j).sub continuousOn_const))) (fun τ h => h2 U hU τ h x hx) τ h
    rwa [U.closed_of_finiteDimensional.closure_eq] at this
  · have k := add_mem (F.key i j Λ hΛ _ (F.adjoinLeSubmodule γ⁻¹ τ h) τ h _ (spanInsertMemSubmodule hy)) hD
    rw [subIdentity_12, LinearMap.sub_apply, sub_add_cancel, (toRIdentity l2Impl _ (F.mem τ h j)).2, (toRIdentity l2Impl _ (F.mem τ h i)).2,
      map_inv, map_inv] at k
    have := spanInsertMemSubmodule_2 (hΛ γ) _ k
    rwa [← spanInsertIdentity_2, xIdentity_20, xIdentity_20, ← spanInsertIdentity, ← spanInsertIdentity] at this⟩

end SiegelModularVarieties.GaloisOrbitLemmas.G
