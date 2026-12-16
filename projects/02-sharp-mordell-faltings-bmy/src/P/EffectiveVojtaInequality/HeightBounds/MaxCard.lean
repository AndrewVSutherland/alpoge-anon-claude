module
public import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point

@[expose] public section

noncomputable section
namespace Arithmetic.V.MvPolynomialEvalCondition_2
open Arithmetic ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

theorem depBound (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {a b : ℝ} (h : a ≤ b) :
    submoduleDep p dep K ω a ≤ submoduleDep p dep K ω b := by
  intro f hf
  rw [submoduleDep, MvPolynomial.mem_restrictSupport_iff] at hf ⊢
  exact fun m hm => (show asIdealEqP p ω m ≤ a from hf hm).trans h

theorem nullBound {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ U j := by
  have hk' : (k : ℝ) ≤ k' := Nat.cast_le.2 hk
  have h0 : submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r :=
    Submodule.map_mono (inf_le_inf_left _ (depBound p _ K 1 hk'))
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf_right _ (depBound p _ K 1 hk'))
      (iInf_mono fun f => Submodule.mul_le.2 fun a ha b hb =>
        Submodule.mul_mem_mul (sup_le_sup (sup_le_sup le_rfl h0) ih ha) (depBound p _ K 1 hk' hb)))

theorem hkCastLe {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k k' J₀ Q : ℕ} (hk : 0 < k)
    (hkkImpl : k ≤ k') (h : NumberFieldFinrankCondition_11 d ι κ n s k' J₀ Q) : NumberFieldFinrankCondition_11 d ι κ n s k J₀ Q := by
  intro F _ _ hF J z ρ u g τ γ M hJImpl hD hz hρ hu hM hMk
  have hk' : (k : ℝ) ≤ k' := Nat.cast_le.2 hkkImpl
  have hJ0Impl : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJImpl
  have hinv : 1 / (k' : ℝ) ≤ 1 / k := one_div_le_one_div_of_le (Nat.cast_pos.2 hk) hk'
  obtain ⟨p, hp, σ, h1, h2, h3, h4⟩ := h F hF J z ρ u g τ γ M hJImpl hD hz
    (fun i => ⟨(hρ i).1.trans hkkImpl, (hρ i).2⟩)
    (fun j hj => ⟨(hu j hj).1.trans hkkImpl, (hu j hj).2.1, (hu j hj).2.2.1,
      le_trans (by linarith) (hu j hj).2.2.2⟩)
    hM (hMk.trans (mul_le_mul_of_nonneg_right hk' hJ0Impl))
  exact ⟨p, hp, σ, h1, lt_of_le_of_lt hkkImpl h2, h3, fun G hG => h4 G (nullBound hkkImpl _ _ _ _ s hG)⟩

theorem maxCard {constantSizeCImpl blockSizeImpl : ℕ → ℕ} (hM : ComputableMonotoneCondition) (hC : CardConstantSizeCCondition constantSizeCImpl) (hO : BlockSizeCardCondition blockSizeImpl) :
    ArithmeticCondition_64 := by
  intro d ι κ _ _ n s k hn hk
  obtain ⟨m, hm⟩ : ∃ m, m = max k (max (Fintype.card ι) (max (Fintype.card κ) (max d (max n s)))) := ⟨_, rfl⟩
  have injRingHom : k ≤ m := by omega
  have hCardIdentity_59 : Fintype.card ι ≤ m := by omega
  have realInProof_62 : Fintype.card κ ≤ m := by omega
  have hdm : d ≤ m := by omega
  have hnm : n ≤ m := by omega
  have hsmImpl : s ≤ m := by omega
  have hsq : m * m ≤ blockSizeImpl m := by rw [← sq]; exact hO.1 m
  have hBlockSizeEqLeTrans : m ≤ blockSizeImpl m := le_trans (Nat.le_mul_of_pos_left m (by omega)) hsq
  obtain ⟨𝒯, hT, h⟩ := hC (ι × Fin d) (κ × Fin d) Unit n s (blockSizeImpl m)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul hCardIdentity_59 hdm).trans hsq)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul realInProof_62 hdm).trans hsq)
    (by rw [Fintype.card_unit]; omega) hn (hnm.trans hBlockSizeEqLeTrans) (hsmImpl.trans hBlockSizeEqLeTrans)
  obtain ⟨J₀, Q, hH⟩ := existsNilCons hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, hkCastLe hk injRingHom (hO.2 d ι κ n s m _ _ hCardIdentity_59 realInProof_62 hdm hn hnm hsmImpl (h J₀ Q hH))⟩

end Arithmetic.V.MvPolynomialEvalCondition_2
