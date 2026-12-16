import P.BombieriLangHeights.HeightTransferSites.FinFactorialBound
import P.DiophantineApplications.CurveDerivativeSizes.FinIsAlgebraic
import P.BombieriLangHeights.HeightTransferSites.MvPolynomialDataCondition2
import P.BombieriLangHeights.DivisorialModels.ExplicitInequalities
import P.BombieriLangHeights.DivisorialModels.FramesCone
import P.EffectiveFunctionFields.SpecialisationHeights.Filter
import P.EffectiveFunctionFields.DivisorialForms.Filter
import P.BombieriLangHeights.HeightTransferSites.IdxBasis
import P.BombieriLangHeights.HeightTransferSites.Chart

namespace Arithmetic.TwoTopTheory

open V.EffectiveForm MilnorWood MilnorWood.TupleHeightInequality

structure SchemeBranchSmoothCurveIntegralData (G : ℕ → ℕ) : Prop where
  good : ValuationCondition G
  bGt : SizeCalculus.ModelCondition G
  algebraicIndependentGtIdeal : HeightTransfer.PrimeCharPCondition G (jump G)
  impArithmeticGt : ChainLiftValidData G MvPolynomialDataCondition_4

theorem jumpInProof_10 {G₀ G K : ℕ → ℕ} (h₀ : ValuationCondition G) (hK : ValuationCondition K) (le : ∀ b, jump^[9] G b ≤ K b) (hLe_70 : ∀ b, G₀ b ≤ K b)
    (v : DivisorialModels.RegularConditionCondition G₀) : SchemeBranchSmoothCurveIntegralData (jump K) := by
  have t := denNum (h₀.valuationConditionEffectiveForm 3) fun _ h => liftConditionHmonoHG _ _ ⟨h₀, h⟩
  have nine : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[9] G = f (f (f (f (f (f (f^[3] G)))))) := fun _ => rfl
  rw [nine] at le
  generalize jump (jump^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.jumpImpl.jumpImpl.jumpImpl.jumpImpl
  have down : ∀ {A P}, (∀ b, A b ≤ K b) → ChainLiftValidData A^[99 ^ 0] P → ChainLiftValidData K^[99 ^ 0] P :=
    fun l h _ h' => h _ fun b => (l b).trans (h' b)
  have small := down le ((Cone.jumpInProof_7 t TupleHeightInequality.filterInProof_2 Cone.filterInProof_2).next h₈)
  have bGt := down le (((((t.bGt.next h₄).next h₄.jumpImpl).next h₄.jumpImpl.jumpImpl).next h₄.jumpImpl.jumpImpl.jumpImpl).next h₈)
  have siImpl := hK.liftInProof_3 0 fun _ h => secTwo hLe_70 h (bGt.at hK 0) v
  have smImpl := hK.liftInProof_3 0 fun _ h => HeightTransfer.bGtSmall _ _ h (bGt.at hK 0) (small.at hK 0)
  have mvPolynomialAddBound := (hK.liftInProof_3 1 fun _ h => secTwo_2 h (siImpl.at hK 1) (smImpl.at hK 1)).next hK
  have h₉ := hK.jumpImpl
  have hBGtIdentity_12 := (bGt.next hK).at h₉ 0
  exact ⟨h₉, hBGtIdentity_12, HeightTransfer.idxBasis _ _ (hboundEqn t.lift t.etale t.dual t.ext _ h₉ hBGtIdentity_12), mvPolynomialAddBound⟩

theorem valuationCondition_53 {f : ℕ → ℕ} (hf : Monotone f) (h : ∀ x, 2 ^ (x + 2) ≤ f x) : ValuationCondition f^[5] := by
  refine ⟨hf.iterate 5, fun b => ?_⟩
  have up : ∀ {x y}, x ≤ y → 2 ^ x ≤ f y := fun l => (Nat.pow_le_pow_right two_pos (by omega)).trans (h _)
  have lt : b + 2 ≤ 2 ^ (b + 2) := Nat.lt_two_pow_self.le
  have h₂ : (b + 2) * (b + 2) ≤ f (f b) := by
    refine le_trans ?_ (up ((Nat.mul_le_pow (by norm_num) (b + 2)).trans (h b)))
    rw [two_mul, pow_add 2 (b + 2)]
    exact Nat.mul_le_mul lt lt
  have h₃ : (b + 2) ^ (b + 2) ≤ f (f (f b)) := by
    refine le_trans ?_ (up h₂)
    rw [pow_mul]
    exact Nat.pow_le_pow_left lt _
  exact h₃.trans ((Nat.lt_two_pow_self.le.trans (up le_rfl)).trans (Nat.lt_two_pow_self.le.trans (up le_rfl)))

theorem valuationConditionAck {m : ℕ} (hm : 3 ≤ m) : ValuationCondition (ack m)^[5] := valuationCondition_53 (ack_mono_right m) fun x => by
  have := powLeAck_6 hm x
  have := Nat.two_pow_pos x
  rw [pow_add]
  omega

theorem ackBound_18 (b : ℕ) : DivisorialModels.ackInProof b ≤ (ack 16)^[5] b := by
  have maximalIdealIdentity_2 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  rw [DivisorialModels.ackInProof, three]
  refine jumpLeAck_2 (m := 15) (by norm_num) (jumpLeAck_2 (m := 14) (by norm_num) (jumpLeAck_2 (m := 13) (by norm_num)
    (maximalIdealIdentity_2 _ (ack_mono_right 13) fun x => ?_))) b
  have := add_add_one_le_ack 13 x
  omega

theorem ackBound_49 : ∃ G, SchemeBranchSmoothCurveIntegralData G ∧ (∀ b, G b ≤ ack 18 (b + 5)) ∧ ∀ b, jump (jump G) b ≤ ack 20 (b + 5) := by
  have row : ∀ k b, (ack k)^[5] b ≤ ack (k + 1) (b + 5) := fun k b => Nat.add_comm 5 b ▸ ackBound_8 k 5 b
  have key : ∀ m, 13 ≤ m → (∀ b, DivisorialModels.ackInProof b ≤ (ack m)^[5] b) → ∃ G, SchemeBranchSmoothCurveIntegralData G ∧
      (∀ b, G b ≤ ack (m + 2) (b + 5)) ∧ ∀ b, jump (jump G) b ≤ ack (m + 4) (b + 5) := fun m hm hLe_70 => by
    have le : ∀ b, jump^[9] (ack 4)^[5] b ≤ (ack m)^[5] b := fun b => (jumpLeAck (fun _ => le_rfl) 9 b).trans
      ((ack_mono_right _).iterate_le_of_le (fun x => ack_mono_left x hm) 5 b)
    have h := jumpInProof_10 (valuationConditionAck (by norm_num)) (valuationConditionAck (m := m) (by omega)) le hLe_70 explicitInequalities_2.1.2.1
    have j₁ := jumpLeAck_2 (m := m) (by omega) fun _ => le_rfl
    generalize jump (ack m)^[5] = K at h j₁
    exact ⟨K, h, fun b => (j₁ b).trans (row _ b),
      fun b => (jumpLeAck_2 (by omega) (jumpLeAck_2 (by omega) j₁) b).trans (row _ b)⟩
  exact key 16 (by norm_num) ackBound_18

theorem SchemeBranchSmoothCurveIntegralData.jumpInProof_33 {G : ℕ → ℕ} (k : SchemeBranchSmoothCurveIntegralData G) : ChainLiftValidData (jump G)^[99 ^ 1] MvPolynomialBoundedDegreeCondition_20 :=
  k.good.jumpImpl.liftInProof_3 0 fun _ h => finFactorialBound finIsAlgebraic k.good h k.bGt k.algebraicIndependentGtIdeal (k.impArithmeticGt _ fun _ => le_rfl)

theorem localResolutionDataNeZero : ExplicitInequalitiesImpl :=
  have ⟨_, k, a, b⟩ := ackBound_49
  ⟨k.impArithmeticGt _ a, k.jumpInProof_33.next k.good.jumpImpl (by norm_num) _ b⟩

theorem exists_liftImpl : ∃ G, Lift G (fun g => ack 20 (g + 5)) ∧ MvPolynomialBoundedDegreeCondition_20 G :=
  have ⟨_, k, _, b⟩ := ackBound_49
  ⟨_, k.good.jumpImpl.liftInProof_6 1 fun g => (k.good.jumpImpl.powLeJump (by norm_num) g).trans (b g),
    k.jumpInProof_33 _ fun _ => le_rfl⟩

end Arithmetic.TwoTopTheory
