module
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift
public import P.ThetaNullHeights.SiegelMatrices.WeightedHomogeneousComponentMem

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Fintype

variable {g M s : ℕ} (T : ConeConeFrameData g M) (f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (Δ : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (hf : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.expBound d)
  (hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f))
  (hConeMemRange : ∀ α i, T.cone.eqn α i ∈ Set.range f)
  (hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α)
  (hMatrixGt : ∀ α, (Matrix.of fun i j : T.cone.bound α =>
    pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ α)
  (hspanImpl : ∀ α j, Δ α * f j ∈ Ideal.span (Set.range (T.cone.eqn α)))

def coneInProof_27 : Cone :=
  { T.cone with
    I := Ideal.span (Set.range f)
    submoduleIdentity := fun G hG m => Arithmetic.MatrixConditionSubmonoidSingleData.weightedHomogeneousComponentMem_2 _ f hf hG m
    integral := hq
    etaleCoordinatesElimMem := fun α i => Ideal.subset_span (hConeMemRange α i)
    Δ := Δ
    hIsWeightedHomogeneousGt_2 := fun α => by
      obtain ⟨n, hn, h⟩ := hΔ α
      obtain ⟨m, hm⟩ := T.cone.hIsWeightedHomogeneousGt_2 α
      refine ⟨m, fun d hd => hm ?_⟩
      rw [h, MvPolynomial.coeff_smul, nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) hd
    hMatrixDivisibility := hMatrixGt
    span := fun α G hG => by
      have h := hspanImpl α
      induction hG using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact h j
      | zero => simp
      | add x y _ _ hx hy =>
        rw [mul_add]
        exact add_mem hx hy
      | smul a x _ hx =>
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ a hx }

theorem coneHspan_2 (hI : ∀ j, f j ∈ T.cone.I) :
    (coneInProof_27 T f Δ hf hq hConeMemRange hΔ hMatrixGt hspanImpl).AddSubmonoidModelCondition g M := by
  obtain ⟨hk, hConeEquiv, hConeEquivFrame, value, c, hc, hRealEqTrue⟩ := T.coneInProof_24
  refine ⟨hk, hConeEquiv, hConeEquivFrame, value, c, hc, fun τ hτ => ?_⟩
  obtain ⟨h₁, ⟨α, hα⟩, h₃, h₄⟩ := hRealEqTrue τ hτ
  have hle : Ideal.span (Set.range f) ≤ T.cone.I := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hI j)
  refine ⟨fun G hG => h₁ G (hle hG), ⟨α, fun h₀ => hα ?_⟩, h₃, h₄⟩
  obtain ⟨n, -, he⟩ := hΔ α
  rw [he, map_nsmul]
  exact (congrArg (n • ·) h₀).trans (smul_zero n)

private theorem totalDegreeLeCoeff_3 {σ : Type} {s : ℕ} (k : ℕ) {P : MvPolynomial σ ℤ} (h : Bounded s P) :
    P.totalDegree ≤ 2 ^ (s + k) ∧ ∀ a, |P.coeff a| ≤ ((2 ^ (s + k) : ℕ) : ℤ) := by
  have h₂ : 2 ^ s ≤ 2 ^ (s + k) := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  refine ⟨h.1.trans (Nat.lt_two_pow_self.le.trans h₂), fun a => ?_⟩
  have hc : (P.coeff a).natAbs ≤ 2 ^ s := by
    by_cases ha : a ∈ P.support
    · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha).trans h.2
    · rw [notMem_support_iff.mp ha, Int.natAbs_zero]
      exact Nat.zero_le _
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hc.trans h₂

theorem coneHspan (h : LevelCardFrameConeData T s) (hfb : ∀ j, Bounded s (f j)) (boundedDegree_143 : ∀ α, Bounded s (Δ α))
    (hqb : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧ NatDegreeBoundedDegreeCondition s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f)) :
    (coneInProof_27 T f Δ hf hq hConeMemRange hΔ hMatrixGt hspanImpl).CardEqnCondition (2 ^ (s + arithmeticAbelianHeights_2 g)) := by
  choose q hqm coeffInProof_55 hMaximalIdealIdentity using hqb
  have hsS : s ≤ 2 ^ (s + arithmeticAbelianHeights_2 g) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _))
  have hframe : card (CharZeroDerivationRankGermData g M) ≤ card (Frame g M) := by
    rw [card_fun]
    exact Nat.le_self_pow (by simp) _
  have hlevel := h.level
  obtain ⟨τ, _, y, hy, -, hι, -⟩ := h.sized
  rw [card_sum, card_sum] at hι
  have hθ : card T.cone.θ ≤ s := by
    rw [card_congr T.hConeEquiv]
    omega
  have hΦ : card T.cone.Φ ≤ s := by
    rw [card_congr T.hConeEquivFrame]
    omega
  refine ⟨Finset.univ.image f, q, ?_, ?_, ?_, fun y => ⟨hqm y, hMaximalIdealIdentity y, (coeffInProof_55 y).1.trans hsS,
    fun k => totalDegreeLeCoeff_3 _ ((coeffInProof_55 y).2 k)⟩, hθ.trans hsS, (by omega : card T.cone.η ≤ s).trans hsS,
    hΦ.trans hsS, h.addLtCard.2.2.2.1.trans hsS, fun y => (h.weight y).trans hsS, ?_,
    fun f => totalDegreeLeCoeff_3 _ (h.formsImpl.1 f), fun α => totalDegreeLeCoeff_3 _ (boundedDegree_143 α), fun α i => ?_⟩
  · show Ideal.span ((Finset.univ.image f : Finset _) : Set (MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)) =
      Ideal.span (Set.range f)
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  · exact Finset.card_image_le.trans ((Finset.card_univ.trans (card_fin s)).le.trans hsS)
  · intro G hG
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hG
    exact totalDegreeLeCoeff_3 _ (hfb j)
  · change T.cone.k₁ ≤ _
    rw [T.k₁_eq]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  · obtain ⟨j, hj⟩ := hConeMemRange α i
    have hb := totalDegreeLeCoeff_3 (arithmeticAbelianHeights_2 g) (hfb j)
    rw [hj] at hb
    exact hb

end Arithmetic.AbelianHeights.SizedThetaPresentations
