import P.MixedShimuraVarieties.MixedShimuraData.SubgroupSubalgebraStabCondition
import P.SiegelThetaBounds.MonodromyBounds.InverseGroupAction
import P.SiegelThetaBounds.MonodromyBounds.FourAddMonoidHom

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds.CommuteFourTheory
open Matrix PureShimura.L PureShimura.Dt PureShimura.H PureShimura.MonodromyBounds.Ab
open PureShimura.TorCondition (submoduleBound)
open MixedShimura (ValuationPrimesCastCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n l : ℕ} {D : Dt} {G : Type} [Group G] {ρ : Bool → G →* D.subMembership 3} {𝒯 : Set (Bool → MatrixMvPolynomialCondition D.n ℝ)} {Λ : Set (FlipCondition D.n ℤ)}
  {U V W : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ} {v w : FlipCondition D.n ℤ}

theorem singleIdentity_8 {E : Type} [AddCommGroup E] [Module ℚ E] (B : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] E) (a M : FlipCondition n ℚ) :
    ∑ i, ∑ j, (a * M * aᵀ) i j • B (Pi.single i 1) (Pi.single j 1) = ∑ k, ∑ l, M k l • B (a *ᵥ Pi.single k 1) (a *ᵥ Pi.single l 1) := by
  have e : ∀ k, a *ᵥ Pi.single k 1 = ∑ i, a i k • (Pi.single i 1 : MatrixMvPolynomialCondition n ℚ) := fun k => by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have s : ∀ f : Fin n → Fin n → Fin n → Fin n → E, ∑ i, ∑ j, ∑ l, ∑ k, f i j l k = ∑ k, ∑ l, ∑ j, ∑ i, f i j l k := fun f =>
    calc _ = ∑ p : (Fin n × Fin n) × Fin n × Fin n, f p.1.1 p.1.2 p.2.1 p.2.2 := by simp only [Fintype.sum_prod_type]
      _ = _ := by simp only [Fintype.sum_prod_type_right]
  simp only [e, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul, mul_apply, transpose_apply,
    Finset.sum_mul, Finset.sum_smul]
  rw [s]
  simp only [mul_comm, mul_left_comm]
theorem arithmeticActionInProof_16 (α : D.subMembership 3) (h : ValuationPrimesCastCondition D y v w) : ValuationPrimesCastCondition D (arithmeticAction α.1 y) (α.1.1 * v * α.1⁻¹.1) (α.1.1 * w * α.1⁻¹.1) := by
  obtain ⟨V, N, p, q, t, pr, e⟩ := h
  have auImpl := PbImpl.subgroupEquiv_2 α
  refine ⟨_, N, _, q, (PbImpl.mulVecLinArithmeticAction α t.1).2.2 t, mulVecLinInProof_4 auImpl pr, ?_⟩
  have m : ∀ u : FlipCondition D.n ℤ, (α.1.1 * u * α.1⁻¹.1).map (Int.cast : ℤ → ℚ) = idealIdentity ℚ α.1 * u.map Int.cast * idealIdentity ℚ α.1⁻¹ := fun u =>
    (Matrix.map_mul (f := Int.castRingHom ℚ)).trans (congrArg (· * _) (Matrix.map_mul (f := Int.castRingHom ℚ)))
  have i := (idealIdentityIdentity (R := ℚ) α.1).2
  have u := (detNeZero (R := ℚ) D.mem).isUnit
  have k : idealIdentity ℚ α.1⁻¹ * (isKillingDistinct D.L ℚ)⁻¹ = (isKillingDistinct D.L ℚ)⁻¹ * (idealIdentity ℚ α.1)ᵀ := by
    linear_combination (norm := noncomm_ring) -(isKillingDistinct D.L ℚ)⁻¹ * idealIdentityIdentity_4 (R := ℚ) auImpl * idealIdentity ℚ α.1⁻¹ * (isKillingDistinct D.L ℚ)⁻¹ -
      nonsing_inv_mul _ u * idealIdentity ℚ α.1⁻¹ * (isKillingDistinct D.L ℚ)⁻¹ + (isKillingDistinct D.L ℚ)⁻¹ * (idealIdentity ℚ α.1)ᵀ * isKillingDistinct D.L ℚ * (idealIdentityIdentity (R := ℚ) α.1).1 * (isKillingDistinct D.L ℚ)⁻¹ +
      (isKillingDistinct D.L ℚ)⁻¹ * (idealIdentity ℚ α.1)ᵀ * mul_nonsing_inv _ u
  rw [m, m, m, e, mul_assoc _ (idealIdentity ℚ α.1⁻¹), k, ← mul_assoc, mul_assoc _ (p.map _), mul_smul_comm, smul_mul_assoc]
  generalize v.map (Int.cast : ℤ → ℚ) = z
  refine congrArg _ (Eq.trans ?_ (singleIdentity_8 (LinearMap.mk₂ ℚ (fun a b => ⁅matrixInProof_14 D.L ℚ a, ⁅matrixInProof_14 D.L ℚ b, idealIdentity ℚ α.1 * z * idealIdentity ℚ α.1⁻¹⁆⁆)
    (by simp) (by simp) (by simp) (by simp)) _ _).symm)
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
  change _ = ⁅ad D.L ℚ _, ⁅ad D.L ℚ _, _⁆⁆
  have j : ∀ A, idealIdentity ℚ α.1⁻¹ * (idealIdentity ℚ α.1 * A) = A := fun A => by rw [← mul_assoc, i, one_mul]
  simp only [idealIdentityIdentity_5 auImpl, Ring.lie_def, mul_sub, sub_mul, mul_assoc, j]

def AlgebraicNumbersAddMonoidEndData (C : Set (FlipCondition n ℤ)) (l : ℕ) (P : FlipCondition n ℤ → Prop) : Prop :=
  (∀ w, P w) ∨ ∃ K : Submodule (ZMod l) (FlipCondition n (ZMod l)), (∃ w ∈ C, fractionRingAlgebraMap l w ∉ K) ∧ ∀ w, fractionRingAlgebraMap l w ∉ K → P w
theorem equivLeCard {ι : Type} [Fintype ι] {C : Set (FlipCondition n ℤ)} {P : ι → FlipCondition n ℤ → Prop} (hl : l.Prime) (c : Fintype.card ι < l)
    (h : ∀ i, AlgebraicNumbersAddMonoidEndData C l (P i)) : ∃ w ∈ Submodule.span ℤ C, ∀ i, P i w := by
  classical
  have := Fact.mk hl
  choose K a b using fun i : {i // ¬ ∀ w, P i w} => (h i).resolve_left i.2
  obtain ⟨u, -, m⟩ := Set.exists_of_ssubset (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ
    (fun i => (K i).comap (Submodule.span (ZMod l) (fractionRingAlgebraMap l '' C)).subtype) (fun i e => (a i).elim fun w k =>
      k.2 (Submodule.eq_top_iff'.1 e ⟨_, Submodule.subset_span ⟨w, k.1, rfl⟩⟩)) (by
        rw [ENat.card_eq_coe_fintype_card, ZMod.card]
        exact_mod_cast (Fintype.card_subtype_le _).trans_lt c))
  obtain ⟨w, k, e⟩ : ∃ w ∈ Submodule.span ℤ C, fractionRingAlgebraMap l w = u.1 := Submodule.span_induction
    (p := fun u _ => ∃ w ∈ Submodule.span ℤ C, fractionRingAlgebraMap l w = u) (by rintro _ ⟨w, k, e⟩; exact ⟨w, Submodule.subset_span k, e⟩)
    ⟨0, zero_mem _, by ext; simp⟩ (fun _ _ _ _ ⟨w, k, e⟩ ⟨w', k', e'⟩ => ⟨_, add_mem k k', by rw [← e, ← e']; ext; simp⟩)
    (fun s _ _ ⟨w, k, e⟩ => ⟨_, Submodule.smul_mem _ (s.cast : ℤ) k, by
      rw [← e]; ext; simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, ZMod.intCast_cast, ZMod.cast_id', id]⟩) u.2
  exact ⟨w, k, fun i => by_contra fun q => q (b ⟨i, fun z => q (z w)⟩ w fun z => m
    (Set.mem_biUnion (Finset.mem_univ (⟨i, fun z => q (z w)⟩ : {i // ¬ ∀ w, P i w})) (show u.1 ∈ _ from e ▸ z)))⟩
theorem exactsImpGt {C : Set (FlipCondition n ℤ)} {P : FlipCondition n ℤ → Prop} {q : Prop} (h : q → AlgebraicNumbersAddMonoidEndData C l P) : AlgebraicNumbersAddMonoidEndData C l fun w => q → P w := by
  by_cases k : q
  exacts [Or.imp (fun a w _ => a w) (fun ⟨K, a, b⟩ => ⟨K, a, fun w m _ => b w m⟩) (h k), .inl fun _ a => absurd a k]
theorem impComap (α : D.subMembership 3) {P P' : FlipCondition D.n ℤ → Prop} (k : ∀ w, P (α.1.1 * w * α.1⁻¹.1) → P' w)
    (h : AlgebraicNumbersAddMonoidEndData {w | ValuationPrimesCastCondition D (arithmeticAction α.1 y) (α.1.1 * v * α.1⁻¹.1) w} l P) : AlgebraicNumbersAddMonoidEndData {w | ValuationPrimesCastCondition D y v w} l P' := by
  refine h.imp (fun a w => k w (a _)) fun ⟨K, ⟨w, a, b⟩, c⟩ => ⟨K.comap (LinearMap.mulRight _ (fractionRingAlgebraMap l α.1⁻¹.1) ∘ₗ
    LinearMap.mulLeft _ (fractionRingAlgebraMap l α.1.1)), ⟨α.1⁻¹.1 * w * α.1.1, ?_, fun m => b ?_⟩, fun w m => k w (c _ (by rwa [PbImpl.mulIdentity_25, PbImpl.mulIdentity_25]))⟩
  · have := arithmeticActionInProof_16 α⁻¹ a
    rw [Subgroup.coe_inv, PbImpl.arithmeticActionIdentity_2, inv_inv] at this
    simpa only [Set.mem_ofPred_eq, mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] using this
  · have : fractionRingAlgebraMap l α.1.1 * fractionRingAlgebraMap l (α.1⁻¹.1 * w * α.1.1) * fractionRingAlgebraMap l α.1⁻¹.1 ∈ K := m
    simpa only [← PbImpl.mulIdentity_25, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] using this

def Bc (Λ : Set (FlipCondition D.n ℤ)) (a : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∀ z : FlipCondition D.n ℝ, (∀ u ∈ submoduleInProof_67 Λ, Commute u z) → Dd a a z = 0
theorem diagonalIdentity_2 {z : FlipCondition D.n ℝ} (h : ∀ u ∈ Λ, Commute (spanInsert u) z) : ∀ u ∈ submoduleInProof_67 Λ, Commute u z := fun u m =>
  sub_eq_zero.1 (uMembership_2 (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z) ⊥ (fun u k => sub_eq_zero.2 (h u k)) u m)
theorem submoduleIff_78 (Λ : Set (FlipCondition D.n ℤ)) : ∃ W : CoeffConstantZeroCondition D.n, ∀ a, a ∈ submoduleInProof_2 W ↔ Bc Λ a := by
  have f : ∀ (φ : ℝ →ₗ[ℚ] ℚ) (A : FlipCondition D.n ℝ) (z : FlipCondition D.n ℚ), (A * matrixInProof_4 z).map φ = A.map φ * z ∧ (matrixInProof_4 z * A).map φ = z * A.map φ :=
    fun φ A z => by
      constructor <;> ext <;> simp only [matrixInProof_4, mul_apply, map_apply, map_sum] <;> refine Finset.sum_congr rfl fun k _ => ?_
      · rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
      · rw [← Rat.smul_def, map_smul, smul_eq_mul]
  have t : ∀ u : FlipCondition D.n ℤ, spanInsert u = matrixInProof_4 (u.map Int.cast) := fun u => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  refine ⟨⨅ (z : FlipCondition D.n ℚ) (_ : ∀ u ∈ Λ, Commute (u.map Int.cast) z),
    LinearMap.eqLocus (LinearMap.mulRight ℚ z ∘ₗ matrixInProof_14 D.L ℚ) (LinearMap.mulLeft ℚ z ∘ₗ matrixInProof_14 D.L ℚ), fun a => ⟨fun m z c => ?_, fun h => ?_⟩⟩
  · refine sub_eq_zero.2 ((submoduleIff (W := LinearMap.eqLocus (LinearMap.mulRight ℝ z ∘ₗ matrixInProof_14 D.L ℝ) (LinearMap.mulLeft ℝ z ∘ₗ matrixInProof_14 D.L ℝ))).2
      (fun b k => ?_) m)
    change ad D.L ℝ _ * z = z * ad D.L ℝ _
    rw [matrixIdentity_12]
    refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 k (z.map φ)) fun u q =>
      (f φ z _).2.symm.trans ((congrArg (·.map φ) (t u ▸ (c _ (spanInsertMemSubmodule q)).eq)).trans (f φ z _).1)
    rw [map_sub, sub_eq_zero]
    exact congrFun₂ ((f φ z _).2.trans (Eq.trans this (f φ z _).1.symm)) i j
  · refine toRMemSubmodule.2 fun φ => (Submodule.mem_iInf _).2 fun z => (Submodule.mem_iInf _).2 fun c => ?_
    have e : (ad D.L ℝ a).map φ = ad D.L ℚ (φ ∘ a) := by
      ext; simp [ad, Matrix.sum_apply, mul_comm (a _), ← zsmul_eq_mul, mul_comm (φ _)]
    have := congrArg (·.map φ) (sub_eq_zero.1 (h (matrixInProof_4 z) (diagonalIdentity_2 fun u q => by
      rw [t]; exact (mulIdentity_4 _ _).symm.trans ((congrArg matrixInProof_4 (c u q).eq).trans (mulIdentity_4 _ _)))))
    exact show ad D.L ℚ (φ ∘ a) * z = z * ad D.L ℚ (φ ∘ a) from e ▸ (f φ _ z).1.symm.trans (Eq.trans this (f φ _ z).2)
theorem Bc.ad (st : Stab (Dd y y) Λ) (h : Bc Λ x) : Bc Λ (ad D.L ℝ y *ᵥ x) := fun z c => by
  have a := h z c
  have b := h (Dd y y z) fun u m => by
    have p := (c u m).eq
    have q := (c _ (st u m)).eq
    rw [mulIdentity_55] at q ⊢
    change _ * _ = _ * _
    linear_combination (norm := noncomm_ring) PureShimura.ad D.L ℝ y * p - p * PureShimura.ad D.L ℝ y - q
  simp only [mulIdentity_55, mulIdentity_3] at a b ⊢
  linear_combination (norm := noncomm_ring) PureShimura.ad D.L ℝ y * a - a * PureShimura.ad D.L ℝ y - b
def addSubgroupInProof_2 (𝒯 : Set (Bool → MatrixMvPolynomialCondition D.n ℝ)) (v : FlipCondition D.n ℤ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∃ V W, D.valuationPrimes V y ∧ V ≠ ⊥ ∧ V ≤ W ∧ submoduleInProof_2 W ⊓ D.pp y ≤ submoduleInProof_2 V ∧
  (∀ t ∈ 𝒯, D.SubSubmoduleCondition W (t false)) ∧ ∀ a ∈ submoduleInProof_2 V, Dd a a (spanInsert v) = 0
theorem fderivEqZero (lv : F.CanonicalHeightsImpl) (F : FamImpl ρ 𝒯) {s} (hs : s ∈ 𝒯) (i : IsAlgebraicInlIdentityCondition (ρ false) (ρ false) Λ) (st : Stab (Dd (s false) (s false)) Λ)
    (t : D.valuationPrimes V (s false)) (e : ∀ a ∈ D.pp (s false), a ∈ submoduleInProof_2 V ↔ Bc Λ a) (b : Bc Λ x) (ne : ad D.L ℝ (s false) *ᵥ x ≠ 0)
    (z : ∀ a ∈ submoduleInProof_2 V, Dd a a (spanInsert v) = 0) : addSubgroupInProof_2 𝒯 v (s false) := by
  obtain ⟨W, m⟩ := submoduleIff_78 Λ
  have constantCoeffEqAdd : D.Sub W := fun a p a' p' => submoduleIff_8.1 ((m _).2 fun z c => by
    have u := (m _).1 (submoduleMembership p) z c
    have u' := (m _).1 (submoduleMembership p') z c
    rw [← matrixIdentityMapNegEq_2]
    simp only [mulIdentity_55, mulIdentity_3] at u u' ⊢
    linear_combination (norm := noncomm_ring) ad D.L ℝ (isAdicCompleteIdeal a) * u' + u * ad D.L ℝ (isAdicCompleteIdeal a') - ad D.L ℝ (isAdicCompleteIdeal a') * u - u' * ad D.L ℝ (isAdicCompleteIdeal a))
  have k := @subMemSubmodule_11 _ _ _ _ _ lv F W fun γ a p => submoduleIff_8.1 (by
    rw [TorCondition.matrixIdentity_113, TorCondition.matrixEqArithmeticAction]
    refine (m _).2 fun z c => ?_
    have g := auxTerm (ρ false γ)
    have g' := integrableGtNorm (ρ false γ)
    have := (m _).1 (submoduleMembership p) (spanInsert (ρ false γ)⁻¹.1.1 * z * spanInsert (ρ false γ).1.1) fun u q => by
      have := (c _ (spanInsertMemSubmodule_2 (i γ) u q)).eq
      change _ * _ = _ * _
      generalize spanInsert (ρ false γ).1.1 = A, spanInsert (ρ false γ)⁻¹.1.1 = B at *
      linear_combination (norm := noncomm_ring) B * this * A - g' * u * B * z * A + B * z * A * u * g'
    rw [mulIdentity_55] at this ⊢
    rw [arithmeticActionEqSpanInsert lv]
    generalize spanInsert (ρ false γ).1.1 = A, spanInsert (ρ false γ)⁻¹.1.1 = B, ad D.L ℝ (isAdicCompleteIdeal a) = X at *
    linear_combination (norm := noncomm_ring) A * this * B - A * X * B * z * g + g * z * A * X * B)
  refine ⟨V, W, t, fun h0 => ne ?_, t.2 W constantCoeffEqAdd fun a p => (m a).2 ((e a p.2).1 p.1), fun a p => (e a p.2).2 ((m a).1 p.1),
    fun τ hτ => ⟨(F.mem τ hτ).1 _, constantCoeffEqAdd, fun a p => ?_⟩, z⟩
  · refine (submoduleIff (U := V) (W := ⊥)).2 (fun w k => ?_) ((e _ ⟨_, rfl⟩).2 (b.ad st))
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · rw [← sub_add_cancel (τ false) (s false), addIdentity_2, add_mulVec]
    exact add_mem (k hτ hs (submoduleMembership p)) ((m _).2 (((m _).1 (submoduleMembership p)).ad st))

end PureShimura.MonodromyBounds.CommuteFourTheory
