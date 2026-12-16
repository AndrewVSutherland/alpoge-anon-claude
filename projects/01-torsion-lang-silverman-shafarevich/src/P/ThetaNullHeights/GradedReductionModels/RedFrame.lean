module
public import P.ThetaNullHeights.GradedReductionModels.ConeConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem coeffIdentity_279 {t : WittVector p S}
    (ht : t.coeff 0 = 1) (n : ℕ) (w : WittVector p S) : (t ^ n * w).coeff 0 = w.coeff 0 := by
  rw [WittVector.mul_coeff_zero, ← WittVector.constantCoeff_apply, map_pow,
    WittVector.constantCoeff_apply, ht, one_pow, one_mul]

private theorem coeffIdentity_284 [CharP S p] (hW : PrimeCharPCondition_81)
    {t : WittVector p S} (ht : t.coeff 0 = 1) (w : WittVector p S) :
    (t * w).coeff 1 = w.coeff 1 + t.coeff 1 * w.coeff 0 ^ p := by
  have h := (hW p S).map_mul t w
  simp only [WittVector.constantCoeff_apply, ht, one_pow, one_mul] at h
  rw [h]
  ring

theorem redFrame_2 : ToBaseCondition_2 := by
  intro hW hJImpl hL hS 𝒞
  obtain ⟨c, hc⟩ := hL 𝒞
  refine ⟨c, fun p _ k _ _ _ J 𝒮 𝒜 w ⟨ρ⟩ hg finrankInProof_23 D _ x hx hxJ => ?_⟩
  have hptImpl : ∀ j, ∃ (x' : 𝒮.Red →ₐ[k] k) (f : 𝒮.Frame),
      (∀ l, x' (ρ.mvPolynomialRed (X l)) = (x j l).coeff 0) ∧ 𝒜.RegularImpl (x' : 𝒮.Red →+* k) ∧
        x' (𝒮.red (𝒮.jacobian f)) ≠ 0 := by
    intro j
    obtain ⟨hI, α, hα⟩ := hx j
    obtain ⟨x', -, -, hX, hG, -⟩ := hJImpl p k 𝒞 J 𝒮 𝒜 ρ k (x j) hI (hxJ j)
    obtain ⟨hreg, f, hf⟩ := ρ.regular x' α (by rw [hG]; exact hα.ne_zero)
    exact ⟨x', f, hX, hreg, hf⟩
  choose x' f hX hreg hjacImpl using hptImpl
  obtain ⟨P, hP, hPdegInProof_2⟩ := hS p k 𝒮 𝒜 D (fun _ => k) x'
    (fun j i => (x j (.inl (ρ.rootIff_2 (f j) i))).coeff 1) f hreg hjacImpl
  have hcoeff : ∀ f (I : 𝒮.Coord →₀ ℕ), (P f).coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ (P f).coeff I ∈ 𝒮.grade d := by
    intro f I
    refine (hP.coeff_mem f I).imp_right fun ⟨d, hd, hmem⟩ => ⟨d, ?_, hmem⟩
    rw [finrankInProof_23] at hd
    exact_mod_cast hd
  choose Q hHomogeneousComponentIsHomogeneous hDegreeEqWithBot hcoeffInProof_7 hDiagonalFMembership using fun f => hc p k J 𝒮 𝒜 ρ f w (P f) (hcoeff f)
  have hinImpl : ∀ f, Function.extend ρ.index Q 0 (ρ.index f) = Q f :=
    ρ.index.injective.extend_apply Q 0
  have hout : ∀ φ, φ ∉ Set.range ρ.index → Function.extend ρ.index Q 0 φ = 0 :=
    fun φ h => Function.extend_apply' _ _ _ h
  refine ⟨Function.extend ρ.index Q 0, fun φ => ?_, fun j => ⟨ρ.index (f j), ?_⟩, ?_⟩
  · by_cases h : φ ∈ Set.range ρ.index
    · obtain ⟨f, rfl⟩ := h
      rw [hinImpl]
      exact ⟨hHomogeneousComponentIsHomogeneous f, hDegreeEqWithBot f, (hcoeffInProof_7 f).trans (hP.totalDegree_le f)⟩
    · rw [hout φ h]
      exact ⟨isWeightedHomogeneous_zero _ _ _, by rw [totalDegree_zero]; exact Nat.zero_le _,
        by rw [weightedTotalDegree_zero]; exact bot_le⟩
  · rw [hinImpl, hDiagonalFMembership (f j) k (x j) (x' j) (hX j)]
    exact hPdegInProof_2 j
  intro A _ _ y hy hyJImpl
  obtain ⟨hI, α, hα⟩ := hy
  obtain ⟨xA, δ, hδ, hX', hG, hPowEqInvMulCancel⟩ := hJImpl p k 𝒞 J 𝒮 𝒜 ρ A y hI hyJImpl
  have hcov := ρ.covers A xA α (by simp only [AlgHom.coe_toRingHom, hG]; exact hα)
  have hvalImpl : ∀ f, 𝒮.valueImpl xA δ f (P f) = ev k _ y (Q f) := by
    intro f
    rw [hDiagonalFMembership f A y xA hX', UltrafilterTendstoTendstoCharZero.valueImpl]
    congr 1
    funext i
    rw [ρ.frame_eq, hPowEqInvMulCancel, aeval_X]
  have hzeroImpl : ∀ φ, φ ∉ Set.range ρ.index → (aeval y (𝒞.W φ)).coeff 0 ^ (p * 𝒮.dim) = 0 := by
    intro φ h
    rw [← hG, ρ.hRedEqCastRingHom, ρ.hCastRingHomEqZero φ h, map_zero]
    exact zero_pow (Nat.mul_pos (Fact.out : p.Prime).pos hg).ne'
  refine ⟨fun φ φ' => ?_, fun φ t ht => ?_⟩
  · by_cases h : φ ∈ Set.range ρ.index
    · by_cases h' : φ' ∈ Set.range ρ.index
      · obtain ⟨f, rfl⟩ := h
        obtain ⟨f', rfl⟩ := h'
        have := hP.cross A xA δ hcov hδ f f'
        rw [hvalImpl, hvalImpl, ρ.mulEqDerivative, ρ.mulEqDerivative] at this
        simp only [AlgHom.coe_toRingHom, hG] at this
        rw [hinImpl, hinImpl]
        exact this
      · rw [hout φ' h', map_zero, mul_zero, hzeroImpl φ' h', zero_mul]
    · rw [hout φ h, map_zero, mul_zero, hzeroImpl φ h, zero_mul]
  · by_cases h : φ ∈ Set.range ρ.index
    · obtain ⟨f, rfl⟩ := h
      have hExpBoundIdentity : ∀ l, xA (ρ.mvPolynomialRed (X l)) = (t ^ 𝒞.expBound l * y l).coeff 0 := fun l => by
        rw [coeffIdentity_279 ht, hX']
      rw [hinImpl, hDiagonalFMembership f A _ xA hExpBoundIdentity, hDiagonalFMembership f A y xA hX']
      rcases subsingleton_or_nontrivial A with hA | hA
      · exact Subsingleton.elim _ _
      have : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
      refine Eq.trans ?_ (hP.translate f A xA (fun i => (y (.inl (ρ.rootIff_2 f i))).coeff 1)
        (t.coeff 1))
      congr 1
      funext i
      simp only [Cone.expBound, Sum.elim_inl, pow_one, coeffIdentity_284 hW ht,
        AlgHom.coe_toRingHom, ρ.frame_eq, hG, aeval_X]
    · rw [hout φ h, map_zero, map_zero]

end Arithmetic.AbelianHeights.PDerivationLifts
