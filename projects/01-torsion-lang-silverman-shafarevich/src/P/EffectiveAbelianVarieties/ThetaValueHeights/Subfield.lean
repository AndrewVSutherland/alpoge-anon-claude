import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.RationalPeriodLattices.Submodule
import P.EffectiveAbelianVarieties.ThetaValueHeights.FinrankBound

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization Module SubgroupRingAutMatrixActionData

namespace EvenValuationIdentityCondition

variable {g k N : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ}

theorem valuationIdentityIdentity_50 (b : toLexInProof (Fin g) N) : valuationIdentity_18 N X.Ω b = isOfFinOrderEqValuationIdentity X.Ω N (natDegreeEqEval b) := by
  funext a
  have e : existsEncArr (natDegreeEqEval b) = mvPolynomialEqAeval b := by ext <;> simp [existsEncArr, natDegreeEqEval, mvPolynomialEqAeval]
  rw [valuationIdentity_18, valuationIdentityEqIntermediate X.pNeEval, isOfFinOrderEqValuationIdentity, e]

theorem latticeInProof_10 (N₀ : N ≠ 0) (b : toLexInProof (Fin g) N) : VectorCondition X.lattice N (natDegreeEqEval b) := fun l hl => by
  obtain ⟨z, hz⟩ := NatCastPosMemZmultiplesIffTheory.zIdentity_10 (NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem N₀ b) (X.le hl)
  exact ⟨z, by
    rw [← hz, subIsSymm, subIsSymm, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_dotProduct, ← smul_sub, nsmul_eq_mul]⟩

theorem latticeInProof_11 (N₀ : N ≠ 0) (hN : Even N) (b : toLexInProof (Fin g) N) :
    ActionCondition X.Ω X.lattice (N ^ 2) (valuationIdentity_18 N X.Ω b) :=
  valuationIdentityIdentity_50 b ▸ latticeInProof hN (latticeInProof_10 N₀ b)

theorem actionEqY (X : SubgroupRingAutMatrixActionData g k Γ) {n : ℕ} (n₀ : n ≠ 0) :
    ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ ((n * k) ^ (2 * g)).factorial ∧
      ∀ σ ∈ H, ∀ y, n • y = 0 → X.action σ y = y := by
  let T := {y : ZmultiplesCarrier (Fin g) ⧸ X.lattice | n • y = 0}
  have : Finite T := Set.finite_of_encard_le_coe (X.latticeLePow n₀)
  have card : Nat.card T ≤ (n * k) ^ (2 * g) := by
    have := X.latticeLePow n₀
    rw [← Set.Finite.cast_ncard_eq ‹Finite T›] at this
    exact_mod_cast this
  let : MulAction Γ T :=
    { smul σ y := ⟨X.action σ y.1, (map_nsmul _ _ _).symm.trans (by rw [y.2, map_zero])⟩
      one_smul y := Subtype.ext congr($(map_one X.action) y.1)
      mul_smul σ τ y := Subtype.ext congr($(map_mul X.action σ τ) y.1) }
  refine ⟨(MulAction.toPermHom Γ T).ker, ?_, ?_, fun σ h y hy => congr(($h ⟨y, hy⟩).1)⟩
  · rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  · rw [Subgroup.index_ker]
    exact (Subgroup.card_le_card_group _).trans (Nat.card_perm.trans_le (Nat.factorial_le card))

theorem normalCoreDvdIndex {G : Type*} [Group G] (H : Subgroup G) (h : H.index ≠ 0) :
    H.normalCore.index ∣ H.index.factorial := by
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero h
  rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
  exact Subgroup.card_subgroup_dvd_card _

end EvenValuationIdentityCondition

open EvenValuationIdentityCondition in
theorem subfieldInProof_32 : EvenValuationIdentityCondition := by
  unfold EvenValuationIdentityCondition RealCondition_9
  intro g k Γ X N N₀ hN
  have k₀ := X.ne_zero
  obtain ⟨H, H₀, H₁, fix⟩ := actionEqY X (n := 2 * (N ^ 2 * k ^ 2) ^ 2) (by positivity)
  have comapBound : ∀ σ ∈ H, ∃ c : ℂ, c ≠ 0 ∧
      ∀ b, ActionCondition_2 σ.1 (X.action σ) (valuationIdentity_18 N X.Ω b) (c • valuationIdentity_18 N X.Ω b) := fun σ hσ => by
    obtain ⟨c, c₀, hc⟩ := dNeLattice (σ := σ) N₀ hN (fix σ hσ)
    exact ⟨c, c₀, fun b => by rw [valuationIdentityIdentity_50]; exact hc _ (latticeInProof_10 N₀ b)⟩
  have ne : ∀ a, ∃ b, valuationIdentity_18 N X.Ω b a ≠ 0 := fun a => by
    by_contra! h
    exact valuationIdentityNeZero X.pNeEval hN N₀ ((N : ℝ) • a) (funext h)
  refine ⟨⟨N₀, hN, latticeInProof_11 N₀ hN, H, H₀, comapBound⟩, ne, fun d Γ₀ hd => ?_⟩
  have i₀ : (H.map Γ.subtype).index ≠ 0 := by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero H₀ Γ₀
  have dvd := normalCoreDvdIndex _ i₀
  have c₀ : (H.map Γ.subtype).normalCore.index ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero _) dvd
  have c₁ : (H.map Γ.subtype).normalCore.index ≤ (d * factorialInProof_15 g k N).factorial := by
    refine (Nat.le_of_dvd (Nat.factorial_pos _) dvd).trans (Nat.factorial_le ?_)
    rw [Subgroup.index_map_subtype, mul_comm]
    exact Nat.mul_le_mul hd H₁
  obtain ⟨L, _, _, -, i, matrixIdentityToLieHom, mem, -⟩ := rangeIdentity_41 _ c₀
  refine ⟨L, _, ‹_›, i, matrixIdentityToLieHom.trans c₁, fun a ha => ?_⟩
  obtain ⟨b₀, h₀⟩ := ne a
  have fixed (b) : ∀ τ ∈ (H.map Γ.subtype).normalCore,
      τ (valuationIdentity_18 N X.Ω b a / valuationIdentity_18 N X.Ω b₀ a) = valuationIdentity_18 N X.Ω b a / valuationIdentity_18 N X.Ω b₀ a := by
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.1 (Subgroup.normalCore_le _ hτ)
    obtain ⟨c, c₀, hc⟩ := comapBound σ hσ
    obtain ⟨κ, infinitePlaceInProof, hκ⟩ := ha σ N N₀ hN
    have e (b') : σ.1 (valuationIdentity_18 N X.Ω b' a) = κ * (c • valuationIdentity_18 N X.Ω b') a :=
      hκ _ _ (latticeInProof_11 N₀ hN b')
        ((submoduleInProof_79 X.Ω X.lattice (N ^ 2)).smul_mem c (latticeInProof_11 N₀ hN b')) (hc b')
    rw [Subgroup.coe_subtype, map_div₀, e, e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ infinitePlaceInProof, mul_div_mul_left _ _ c₀]
  choose y hy using fun b => mem _ (fixed b)
  refine ⟨y, valuationIdentity_18 N X.Ω b₀ a, h₀, funext fun b => ?_⟩
  rw [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul]
  field_simp

end ExplicitAbelianVarieties.ThetaHeights
