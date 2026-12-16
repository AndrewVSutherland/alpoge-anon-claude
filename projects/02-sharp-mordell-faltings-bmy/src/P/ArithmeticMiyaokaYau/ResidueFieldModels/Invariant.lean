import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace closedCondition_9

theorem isGaloisInProof (F : Type) [Field F] [NumberField F] [Algebra F AlgebraicClosureCarrier] : IsGalois F AlgebraicClosureCarrier := by
  have : IsScalarTower ℚ F AlgebraicClosureCarrier := IsScalarTower.of_algebraMap_eq fun x => by
    rw [eq_ratCast (algebraMap ℚ AlgebraicClosureCarrier), eq_ratCast (algebraMap ℚ F), map_ratCast]
  have : Algebra.IsAlgebraic F AlgebraicClosureCarrier := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F AlgebraicClosureCarrier := ⟨inferInstance, inferInstance⟩
  exact IsAlgClosure.isGalois F AlgebraicClosureCarrier

theorem submoduleEqTop_26 (F : Type) [Field F] [NumberField F] [Algebra F AlgebraicClosureCarrier] {n : ℕ} (c : Fin n → AlgebraicClosureCarrier)
    (hc : LinearIndependent F c) :
    Submodule.span AlgebraicClosureCarrier (Set.range fun γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier => fun j => γ (c j)) = ⊤ := by
  classical
  have := isGaloisInProof F
  by_contra hT
  obtain ⟨f, rEqZero, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hT)
  set Rel : Set (Fin n → AlgebraicClosureCarrier) :=
    {b | b ≠ 0 ∧ ∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, ∑ j, b j * γ (c j) = 0} with arithmeticAllDegreesForm
  have hex : ∃ k, ∃ b ∈ Rel, (Finset.univ.filter fun j => b j ≠ 0).card = k := by
    refine ⟨_, fun j => f (fun i => if j = i then 1 else 0), ⟨?_, fun γ => ?_⟩, rfl⟩
    · intro h
      apply rEqZero
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.pi_apply_eq_sum_univ f x, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun h i
      simp only [Pi.zero_apply] at this
      rw [this, smul_zero]
    · have h := hf (Submodule.subset_span ⟨γ, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at h
      simpa [smul_eq_mul, mul_comm] using h
  let mvPolynomialInProof := Nat.find hex
  obtain ⟨b, hb, hbkImpl⟩ := Nat.find_spec hex
  have hminImpl : ∀ b' ∈ Rel, mvPolynomialInProof ≤ (Finset.univ.filter fun j => b' j ≠ 0).card :=
    fun b' hb' => Nat.find_min' hex ⟨b', hb', rfl⟩
  obtain ⟨i0, hMvPolynomialIdentity_9⟩ := Function.ne_iff.1 hb.1
  have hi0Impl : b i0 ≠ 0 := hMvPolynomialIdentity_9
  set b1Impl : Fin n → AlgebraicClosureCarrier := fun j => (b i0)⁻¹ * b j with hb1
  have hInvMulCancelIdentity_3 : b1Impl i0 = 1 := inv_mul_cancel₀ hi0Impl
  have hCoeffIdentity_48 : ∀ j, b j = 0 → b1Impl j = 0 := fun j h => by simp [hb1, h]
  have hSumIdentity_78 : ∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, ∑ j, b1Impl j * γ (c j) = 0 := fun γ => by
    simp only [hb1, mul_assoc, ← Finset.mul_sum, hb.2 γ, mul_zero]
  have hfix : ∀ (δ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) j, δ (b1Impl j) = b1Impl j := by
    intro δ
    by_contra hNeInProof
    push Not at hNeInProof
    set b2Impl : Fin n → AlgebraicClosureCarrier := fun j => b1Impl j - δ (b1Impl j) with hb2
    have hRel_4 : b2Impl ≠ 0 := by
      obtain ⟨j, hj⟩ := hNeInProof
      exact Function.ne_iff.2 ⟨j, sub_ne_zero.2 (Ne.symm hj)⟩
    have hSumIdentity_42 : ∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, ∑ j, b2Impl j * γ (c j) = 0 := by
      intro γ
      have h1 := hSumIdentity_78 γ
      have h2 := congrArg δ (hSumIdentity_78 (γ.trans δ.symm))
      simp only [map_sum, map_mul, map_zero, AlgEquiv.trans_apply,
        AlgEquiv.apply_symm_apply] at h2
      simp only [hb2, sub_mul, Finset.sum_sub_distrib, h1, h2, sub_zero]
    have hlt : (Finset.univ.filter fun j => b2Impl j ≠ 0).card < mvPolynomialInProof := by
      show _ < Nat.find hex
      rw [← hbkImpl]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨i0, ?_, ?_⟩
      · intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hj h
        apply hj
        simp [hb2, hCoeffIdentity_48 j h]
      · simp [hi0Impl]
      · simp [hb2, hInvMulCancelIdentity_3]
    exact absurd (hminImpl b2Impl ⟨hRel_4, hSumIdentity_42⟩) (not_le.2 hlt)
  have hmem : ∀ j, ∃ a : F, algebraMap F AlgebraicClosureCarrier a = b1Impl j := fun j => by
    have : b1Impl j ∈ (⊥ : IntermediateField F AlgebraicClosureCarrier) :=
      (InfiniteGalois.mem_bot_iff_fixed _).2 (fun δ => hfix δ j)
    exact IntermediateField.mem_bot.1 this
  choose a ha using hmem
  have hsum : ∑ j, a j • c j = 0 := by
    have := hSumIdentity_78 AlgEquiv.refl
    simpa [Algebra.smul_def, ha] using this
  have h0 := ha i0
  rw [Fintype.linearIndependent_iff.1 hc a hsum i0, map_zero, hInvMulCancelIdentity_3] at h0
  exact zero_ne_one h0

section

variable {F K₀ K : Type} [Field F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F AlgebraicClosureCarrier] [Algebra K₀ K] [Algebra AlgebraicClosureCarrier K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F AlgebraicClosureCarrier K]

theorem fEqSum_2 [NumberField F] (hadj : adjoin AlgebraicClosureCarrier (Set.range (algebraMap K₀ K)) = ⊤) (f : K) :
    ∃ a : AlgebraicClosureCarrier →₀ K₀, f = a.sum fun c k => algebraMap AlgebraicClosureCarrier K c * algebraMap K₀ K k := by
  have := isGaloisInProof F
  have halg : ∀ x ∈ Set.range (algebraMap AlgebraicClosureCarrier K), IsAlgebraic K₀ x := by
    rintro _ ⟨c, rfl⟩
    have hc : IsAlgebraic F c := Algebra.IsAlgebraic.isAlgebraic c
    exact (hc.algHom (IsScalarTower.toAlgHom F AlgebraicClosureCarrier K)).tower_top K₀
  have htop : IntermediateField.adjoin K₀ (Set.range (algebraMap AlgebraicClosureCarrier K)) = ⊤ := by
    set L := IntermediateField.adjoin K₀ (Set.range (algebraMap AlgebraicClosureCarrier K)) with hL
    let L' : IntermediateField AlgebraicClosureCarrier K := L.toSubfield.toIntermediateField fun c =>
      IntermediateField.subset_adjoin K₀ _ ⟨c, rfl⟩
    have hle : adjoin AlgebraicClosureCarrier (Set.range (algebraMap K₀ K)) ≤ L' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact L.algebraMap_mem k
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ L' := hle (hadj ▸ IntermediateField.mem_top)
    exact hx
  have hf : f ∈ Algebra.adjoin K₀ (Set.range (algebraMap AlgebraicClosureCarrier K)) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg, htop]
    simp
  have hclImpl : (Submonoid.closure (Set.range (algebraMap AlgebraicClosureCarrier K)) : Set K) =
      Set.range (algebraMap AlgebraicClosureCarrier K) := by
    refine le_antisymm ?_ Submonoid.subset_closure
    intro x hx
    have := (Submonoid.closure_le (S := (algebraMap AlgebraicClosureCarrier K).rangeS.toSubmonoid)).2
      (fun y hy => hy) hx
    exact this
  have hf' : f ∈ Submodule.span K₀ (Set.range (algebraMap AlgebraicClosureCarrier K)) := by
    have := (Subalgebra.mem_toSubmodule _).2 hf
    rwa [Algebra.adjoin_eq_span, hclImpl] at this
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf'
  refine ⟨a, ?_⟩
  rw [← ha]
  simp only [Finsupp.sum, Algebra.smul_def, mul_comm]

theorem linearIndependentEqAlgebraMap [NumberField F] (hadj : adjoin AlgebraicClosureCarrier (Set.range (algebraMap K₀ K)) = ⊤)
    (f : K) :
    ∃ (m : ℕ) (b : Fin m → AlgebraicClosureCarrier) (k : Fin m → K₀), LinearIndependent F b ∧
      f = ∑ l, algebraMap AlgebraicClosureCarrier K (b l) * algebraMap K₀ K (k l) := by
  obtain ⟨a, rfl⟩ := fEqSum_2 (F := F) hadj f
  set C := Submodule.span F (a.support : Set AlgebraicClosureCarrier)
  have : FiniteDimensional F C := FiniteDimensional.span_finset F a.support
  let bbImpl := Module.finBasis F C
  have hmem : ∀ c : a.support, (c : AlgebraicClosureCarrier) ∈ C := fun c => Submodule.subset_span c.2
  let r : a.support → Fin (Module.finrank F C) → F := fun c => bbImpl.repr ⟨c, hmem c⟩
  refine ⟨_, fun l => (bbImpl l : AlgebraicClosureCarrier), fun l => ∑ c : a.support, r c l • a c, ?_, ?_⟩
  · exact bbImpl.linearIndependent.map' C.subtype (Submodule.ker_subtype C)
  · have hc : ∀ c : a.support,
        (c : AlgebraicClosureCarrier) = ∑ l, algebraMap F AlgebraicClosureCarrier (r c l) * (bbImpl l : AlgebraicClosureCarrier) := by
      intro c
      have := congrArg Subtype.val (bbImpl.sum_repr ⟨c, hmem c⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] at this
      exact this.symm
    rw [Finsupp.sum, ← Finset.sum_coe_sort a.support]
    simp only [hc]
    simp only [map_sum, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

end closedCondition_9

namespace closedCondition_9

section

variable {F K₀ K : Type} [Field F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F AlgebraicClosureCarrier] [Algebra K₀ K] [Algebra AlgebraicClosureCarrier K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F AlgebraicClosureCarrier K]

theorem subfieldCarrierEq (hadj : adjoin AlgebraicClosureCarrier (Set.range (algebraMap K₀ K)) = ⊤) (X : Frame AlgebraicClosureCarrier K)
    (d : Derivation F K₀ K₀) (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a))
    (σ : K ≃+* K) (γ : AlgebraicClosureCarrier ≃+* AlgebraicClosureCarrier)
    (algebraMapInProof_167 : ∀ c, σ (algebraMap AlgebraicClosureCarrier K c) = algebraMap AlgebraicClosureCarrier K (γ c))
    (algebraMapInProof_146 : ∀ a, σ (algebraMap K₀ K a) = algebraMap K₀ K a) (x : K) :
    X.D (σ x) = σ (X.D x) := by
  let S : Subfield K :=
    { carrier := {x | X.D (σ x) = σ (X.D x)}
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, hx, hy]
        simp only [smul_eq_mul, map_add, map_mul]
      one_mem' := by simp
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        simp only [map_add, hx, hy]
      zero_mem' := by simp
      neg_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        simp only [map_neg, hx]
      inv_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [map_inv₀, Derivation.leibniz_inv, Derivation.leibniz_inv, hx]
        simp only [smul_eq_mul, map_mul, map_neg, map_pow, map_inv₀] }
  let E : IntermediateField AlgebraicClosureCarrier K := S.toIntermediateField fun c => by
    show X.D (σ _) = σ (X.D _)
    rw [algebraMapInProof_167, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  have hle : adjoin AlgebraicClosureCarrier (Set.range (algebraMap K₀ K)) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    show X.D (σ _) = σ (X.D _)
    rw [algebraMapInProof_146, hD, algebraMapInProof_146]
  have hx : x ∈ E := hle (hadj ▸ IntermediateField.mem_top)
  exact hx

theorem pEqQ_2 {P Q : PlaceImpl AlgebraicClosureCarrier K} (h : P.R = Q.R) : P = Q := by
  cases P; cases Q; cases h; rfl

theorem invariant (hL : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]
    (hadj : adjoin AlgebraicClosureCarrier (Set.range (algebraMap K₀ K)) = ⊤) (X : Frame AlgebraicClosureCarrier K)
    (d : Derivation F K₀ K₀) (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a))
    (σ : K ≃+* K) (γ : AlgebraicClosureCarrier ≃+* AlgebraicClosureCarrier)
    (algebraMapInProof_167 : ∀ c, σ (algebraMap AlgebraicClosureCarrier K c) = algebraMap AlgebraicClosureCarrier K (γ c))
    (algebraMapInProof_146 : ∀ a, σ (algebraMap K₀ K a) = algebraMap K₀ K a) (w : ℕ) (f : K)
    (hf : f ∈ X.R w 0) : σ f ∈ X.R w 0 := by
  have hcomm := subfieldCarrierEq hadj X d hD σ γ algebraMapInProof_167 algebraMapInProof_146
  let φ : CommAlgebraMapNeTopData AlgebraicClosureCarrier K K := ⟨σ, γ, algebraMapInProof_167⟩
  let ψ : CommAlgebraMapNeTopData AlgebraicClosureCarrier K K := ⟨σ.symm, γ.symm, fun c => by
    apply σ.injective
    rw [RingEquiv.apply_symm_apply, algebraMapInProof_167, RingEquiv.apply_symm_apply]⟩
  have hback : ∀ Q : PlaceImpl AlgebraicClosureCarrier K, (Q.injectiveIdentity_2 ψ).injectiveIdentity_2 φ = Q := fun Q => by
    apply pEqQ_2
    ext x
    simp [PlaceImpl.injectiveIdentity_2, ValuationSubring.mem_comap, φ, ψ]
  have hK : ∀ P : PlaceImpl AlgebraicClosureCarrier K, X.K (P.injectiveIdentity_2 φ) = X.K P := by
    intro P
    obtain ⟨z, hz⟩ := hL.ratFunc_3 AlgebraicClosureCarrier K P
    have h1 := (hL.ratFunc_12 AlgebraicClosureCarrier K K φ P z).1
    have h2 := (hL.ratFunc_12 AlgebraicClosureCarrier K K φ P (X.D z)).1
    rw [hL.ratFunc_9 AlgebraicClosureCarrier K X P z hz, hL.ratFunc_9 AlgebraicClosureCarrier K X (P.injectiveIdentity_2 φ) (σ z) (h1.trans hz)]
    rw [hcomm]
    exact congrArg Neg.neg h2
  have e : X.R w 0 = pImpl AlgebraicClosureCarrier ((w : ℤ) • X.K + 0) := rfl
  rw [e, hL.placeCondition AlgebraicClosureCarrier K] at hf ⊢
  intro Q
  obtain ⟨P, rfl⟩ : ∃ P : PlaceImpl AlgebraicClosureCarrier K, P.injectiveIdentity_2 φ = Q := ⟨_, hback Q⟩
  have hP := hf P
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, add_zero,
    smul_eq_mul, hK] at hP ⊢
  unfold PlaceImpl.oneLeFinrank at hP ⊢
  have h1 := (hL.ratFunc_12 AlgebraicClosureCarrier K K φ P f).1
  rcases hP with h | h
  · left
    show σ f = 0
    rw [h, map_zero]
  · right
    exact h.trans_eq h1.symm

end

end closedCondition_9

theorem closedCondition_9 : ClosedCondition_14 := by
  intro hL hG injectiveAlgebraMap_25 F K₀ _ _ _ _ logHeightInProof_9 K _ _ _ _ _ _ _ _ X d hadj hx hD w
  obtain ⟨⟨ρ, hPadicIntEqMul, kInProof⟩, -, hind⟩ := hG F K₀ logHeightInProof_9 K X d hadj hx hD
  have hreg : ∀ (w : ℕ) φ, CoeffEvalCondition d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0 :=
    injectiveAlgebraMap_25 F K₀ logHeightInProof_9 K X d hadj hx hD
  have hspanImpl : ∀ w : ℕ,
      X.R w 0 = Submodule.span AlgebraicClosureCarrier (algebraMap K₀ K '' {φ | CoeffEvalCondition d w φ}) := by
    intro w
    apply le_antisymm
    · intro f hf
      obtain ⟨m, b, k, hb, rfl⟩ := closedCondition_9.linearIndependentEqAlgebraMap (F := F) hadj f
      have hk : ∀ l, algebraMap K₀ K (k l) ∈ X.R w 0 := by
        intro l
        let SubmoduleParSubalgebraMatrixBindData : (Fin m → AlgebraicClosureCarrier) →ₗ[AlgebraicClosureCarrier] K :=
          ∑ l, (LinearMap.proj l).smulRight (algebraMap K₀ K (k l))
        have hPowBound_81 : ∀ v, SubmoduleParSubalgebraMatrixBindData v = ∑ l, algebraMap AlgebraicClosureCarrier K (v l) * algebraMap K₀ K (k l) := by
          intro v
          simp [SubmoduleParSubalgebraMatrixBindData, Algebra.smul_def]
        have hle :
            Submodule.span AlgebraicClosureCarrier (Set.range fun γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier => fun j => γ (b j)) ≤
            (X.R w 0).comap SubmoduleParSubalgebraMatrixBindData := by
          rw [Submodule.span_le]
          rintro _ ⟨γ, rfl⟩
          show SubmoduleParSubalgebraMatrixBindData _ ∈ X.R w 0
          rw [hPowBound_81]
          have := closedCondition_9.invariant hL hadj X d hD (ρ γ) γ.toRingEquiv (fun c => hPadicIntEqMul γ c)
            (kInProof γ) w _ hf
          simpa [map_sum, map_mul, hPadicIntEqMul, kInProof] using this
        rw [closedCondition_9.submoduleEqTop_26 F b hb] at hle
        have := hle (Submodule.mem_top (x := Pi.single l 1))
        simpa [hPowBound_81, Pi.single_apply] using this
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k l, (hreg w (k l)).2 (hk l), rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      exact (hreg w φ).1 hφ
  have hgen : finrank AlgebraicClosureCarrier (X.R 1 0) = genusImpl AlgebraicClosureCarrier K := by
    have hCardLeR := hL.saturationInProof AlgebraicClosureCarrier K X X.K
    have algebraMapInProof_152 := hL.ratFunc_7 AlgebraicClosureCarrier K X
    have h0 : finrank AlgebraicClosureCarrier (pImpl AlgebraicClosureCarrier (X.K - X.K)) = 1 := by
      rw [sub_self]
      have hle := hL.finrankCondition AlgebraicClosureCarrier K 0 (by simp [EqnLocallyOpensToBaseData.asIdealEqP])
      have : FiniteDimensional AlgebraicClosureCarrier (pImpl AlgebraicClosureCarrier (0 : EqnLocallyOpensToBaseData AlgebraicClosureCarrier K)) := hL.ratFunc_5 AlgebraicClosureCarrier K 0
      have hpos : 0 < finrank AlgebraicClosureCarrier (pImpl AlgebraicClosureCarrier (0 : EqnLocallyOpensToBaseData AlgebraicClosureCarrier K)) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        refine ⟨⟨1, (hL.placeCondition AlgebraicClosureCarrier K 0 1).2 fun P => Or.inr ?_⟩, ?_⟩
        · have := hL.ratFunc AlgebraicClosureCarrier K P 1 one_ne_zero
          rw [map_one] at this
          simp [this]
        · intro h
          exact one_ne_zero (congrArg Subtype.val h)
      simp [EqnLocallyOpensToBaseData.asIdealEqP] at hle
      omega
    have hX : X.R 1 0 = pImpl AlgebraicClosureCarrier X.K := by simp [Frame.R]
    rw [hX]
    rw [h0] at hCardLeR
    omega
  refine ⟨hspanImpl w, hgen, fun hw hg => ?_⟩
  set g := genusImpl AlgebraicClosureCarrier K with hgdef
  let ιF : K₀ →ₗ[F] K := (IsScalarTower.toAlgHom F K₀ K).toLinearMap
  let S : Submodule F K₀ := ((X.R w 0).restrictScalars F).comap ιF
  have hS : ∀ φ, φ ∈ S ↔ CoeffEvalCondition d w φ := fun φ => (hreg w φ).symm
  have : FiniteDimensional AlgebraicClosureCarrier (X.R w 0) := hL.ratFunc_5 AlgebraicClosureCarrier K _
  have hFinrankIdentity_42 : finrank AlgebraicClosureCarrier (X.R w 0) = dim g w := by
    have e : X.R w 0 = pImpl AlgebraicClosureCarrier ((w : ℤ) • X.K + 0) := rfl
    have hdegImpl : ((w : ℤ) • X.K + 0).asIdealEqP = w * (2 * g - 2) := by
      rw [add_zero, ← hL.ratFunc_7 AlgebraicClosureCarrier K X]
      simp only [EqnLocallyOpensToBaseData.asIdealEqP]
      rw [Finsupp.sum_smul_index (fun _ => rfl), Finsupp.mul_sum]
    have hw' : (2 : ℤ) ≤ w := by exact_mod_cast hw
    have hg' : (2 : ℤ) ≤ g := by exact_mod_cast hg
    have := hL.ratFunc_10 AlgebraicClosureCarrier K ((w : ℤ) • X.K + 0) (by
      rw [hdegImpl]
      nlinarith [mul_le_mul_of_nonneg_right hw' (show (0 : ℤ) ≤ 2 * g - 2 by linarith)])
    rw [hdegImpl] at this
    rw [e]
    show finrank AlgebraicClosureCarrier (pImpl AlgebraicClosureCarrier _) = (2 * w - 1) * (g - 1)
    zify [show 1 ≤ 2 * w by omega, show 1 ≤ g by omega]
    rw [this]
    ring
  have hbound : ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e → (∀ i, e i ∈ S) →
      N ≤ finrank AlgebraicClosureCarrier (X.R w 0) := by
    intro N e he hS'
    have hi := hind N e he
    let v : Fin N → X.R w 0 := fun i => ⟨algebraMap K₀ K (e i), hS' i⟩
    have hcomp : algebraMap K₀ K ∘ e = (X.R w 0).subtype ∘ v := rfl
    rw [hcomp] at hi
    have hvImpl : LinearIndependent AlgebraicClosureCarrier v := LinearIndependent.of_comp _ hi
    simpa using hvImpl.fintype_card_le_finrank
  have hfin : FiniteDimensional F S := by
    let matrixOfApply := Basis.ofVectorSpace F S
    have : Finite (Basis.ofVectorSpaceIndex F S) := by
      by_contra hinf
      rw [not_finite_iff_infinite] at hinf
      let em := Infinite.natEmbedding (Basis.ofVectorSpaceIndex F S)
      let e : Fin (finrank AlgebraicClosureCarrier (X.R w 0) + 1) → K₀ := fun j => (matrixOfApply (em j) : K₀)
      have he : LinearIndependent F e :=
        (matrixOfApply.linearIndependent.comp _ (em.injective.comp Fin.val_injective)).map' S.subtype
          (Submodule.ker_subtype S)
      have := hbound _ e he (fun j => (matrixOfApply (em j)).2)
      omega
    exact Module.Finite.of_basis matrixOfApply
  let bbImpl := Module.finBasis F S
  let e0 : Fin (finrank F S) → K₀ := fun i => (bbImpl i : K₀)
  have he0 : LinearIndependent F e0 := bbImpl.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  have hSubmoduleEqTop_2 : Submodule.span F (Set.range e0) = S := by
    have : Set.range e0 = S.subtype '' Set.range bbImpl := by rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, bbImpl.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hle1 : finrank F S ≤ finrank AlgebraicClosureCarrier (X.R w 0) := hbound _ e0 he0 (fun i => (bbImpl i).2)
  have hle2 : finrank AlgebraicClosureCarrier (X.R w 0) ≤ finrank F S := by
    have : FiniteDimensional AlgebraicClosureCarrier (Submodule.span AlgebraicClosureCarrier (Set.range (algebraMap K₀ K ∘ e0))) :=
      FiniteDimensional.span_of_finite AlgebraicClosureCarrier (Set.finite_range _)
    have hsub : X.R w 0 ≤ Submodule.span AlgebraicClosureCarrier (Set.range (algebraMap K₀ K ∘ e0)) := by
      rw [hspanImpl w, Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      have hAbcAndLogarithmicRadicalBound : φ ∈ Submodule.span F (Set.range e0) := by rw [hSubmoduleEqTop_2]; exact (hS φ).2 hφ
      have hm : ιF φ ∈ (Submodule.span F (Set.range e0)).map ιF :=
        Submodule.mem_map_of_mem hAbcAndLogarithmicRadicalBound
      rw [Submodule.map_span, ← Set.range_comp] at hm
      exact Submodule.span_le_restrictScalars F AlgebraicClosureCarrier _ hm
    calc finrank AlgebraicClosureCarrier (X.R w 0)
        ≤ finrank AlgebraicClosureCarrier (Submodule.span AlgebraicClosureCarrier (Set.range (algebraMap K₀ K ∘ e0))) :=
          Submodule.finrank_mono hsub
      _ ≤ Fintype.card (Fin (finrank F S)) := finrank_range_le_card _
      _ = finrank F S := Fintype.card_fin _
  have hN : finrank F S = dim g w := by rw [← hFinrankIdentity_42]; omega
  have hsurj : Function.Surjective (Fin.cast hN.symm) := fun i => ⟨Fin.cast hN i, by simp⟩
  refine ⟨e0 ∘ Fin.cast hN.symm, he0.comp _ (Fin.cast_injective _), fun φ => ?_⟩
  rw [hsurj.range_comp, hSubmoduleEqTop_2, hS]

end Arithmetic.Parshin.Scheme
