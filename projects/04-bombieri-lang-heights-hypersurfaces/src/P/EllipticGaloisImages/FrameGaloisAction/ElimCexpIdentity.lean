module
public import P.EllipticGaloisImages.TorsionQExpansions.ExistsZMod2
public import P.EllipticGaloisImages.FrameGaloisAction.JInvInvariantNe
public import P.EllipticGaloisImages.FrameGaloisAction.ZModEqElimCexp
public import P.EllipticGaloisImages.WeierstrassPFunction.ToAffinePoint
public import P.EllipticGaloisImages.IsogenyMultipliers.MatrixZModIdentity
public import P.EllipticGaloisImages.TorsionQExpansions.ZModCard
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open WeierstrassCurve.Affine
open scoped MatrixGroups Classical

private noncomputable def latticeInProof_15 (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) : L.lattice ≃ L'.lattice where
  toFun l := ⟨c * l, (h _).2 (by rw [inv_mul_cancel_left₀ hc]; exact l.2)⟩
  invFun l := ⟨c⁻¹ * l, (h _).1 l.2⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ hc _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ hc _)

private lemma powIdentity_178 {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) (n : ℕ) : L'.G n = (c ^ n)⁻¹ * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (latticeInProof_15 L L' hc h).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((c * l : ℂ) ^ n)⁻¹ = (c ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹
  rw [mul_pow, mul_inv]

private lemma weierstrassPIdentity_10 {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) (z : ℂ) :
    L'.weierstrassP (c * z) = (c ^ 2)⁻¹ * L.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (latticeInProof_15 L L' hc h).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (c * z - c * l) ^ 2 - 1 / (c * l) ^ 2 = (c ^ 2)⁻¹ * (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv, mul_sub]

private lemma elimCexpIdentity_6 {V : WeierstrassCurve ℂ} {Λ : PeriodPair} {c : ℂ}
    {σ : ℍ} (p : ℕ) (hΛ : CorollariesCondition_2 V Λ) (hc : c ≠ 0)
    (hLatticeIff : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (periodPair_3 σ).lattice, z = c * ω) (u : Fin 2 → ZMod p) :
    periodPair_2 0 p u σ = V.c₄ * V.c₆ / V.Δ * (weierstrassPInProof V Λ (c * elimCexp p u σ) + V.b₂ / 12) := by
  have h : ∀ z, z ∈ Λ.lattice ↔ c⁻¹ * z ∈ (periodPair_3 σ).lattice := fun z => by
    rw [hLatticeIff]
    refine ⟨?_, fun hz => ⟨_, hz, (mul_inv_cancel_left₀ hc z).symm⟩⟩
    rintro ⟨ω, hω, rfl⟩
    rwa [inv_mul_cancel_left₀ hc]
  have hg₂ : Λ.g₂ = (c ^ 4)⁻¹ * (periodPair_3 σ).g₂ := by
    rw [PeriodPair.g₂, PeriodPair.g₂, powIdentity_178 hc h]
    ring
  have hg₃ : Λ.g₃ = (c ^ 6)⁻¹ * (periodPair_3 σ).g₃ := by
    rw [PeriodPair.g₃, PeriodPair.g₃, powIdentity_178 hc h]
    ring
  have h₄ : V.c₄ = (c ^ 4)⁻¹ * periodPair_6 σ := by
    have h₁ := hΛ.1
    rw [hg₂] at h₁
    rw [periodPair_6]
    linear_combination (-12 : ℂ) * h₁
  have h₆ : V.c₆ = (c ^ 6)⁻¹ * periodPair_8 σ := by
    have h₁ := hΛ.2
    rw [hg₃] at h₁
    rw [periodPair_8]
    linear_combination (-216 : ℂ) * h₁
  have hΔ : V.Δ = (c ^ 12)⁻¹ * periodPair_5 σ := by
    have hr := V.c_relation
    rw [h₄, h₆] at hr
    rw [periodPair_5]
    linear_combination (1 / 1728 : ℂ) * hr
  have hx : weierstrassPInProof V Λ (c * elimCexp p u σ) + V.b₂ / 12 = (c ^ 2)⁻¹ * periodPairWeierstrassP p u σ := by
    rw [weierstrassPInProof, sub_add_cancel, weierstrassPIdentity_10 hc h, periodPairWeierstrassP]
  have hk : (c ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hc)
  rw [h₄, h₆, hΔ, hx]
  rw [show (c ^ 4)⁻¹ * periodPair_6 σ * ((c ^ 6)⁻¹ * periodPair_8 σ) / ((c ^ 12)⁻¹ * periodPair_5 σ) *
      ((c ^ 2)⁻¹ * periodPairWeierstrassP p u σ) =
      (c ^ 12)⁻¹ * (periodPair_6 σ * periodPair_8 σ * periodPairWeierstrassP p u σ) / ((c ^ 12)⁻¹ * periodPair_5 σ) by ring,
    mul_div_mul_left _ _ hk]
  rfl

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem elimCexpIdentity_2 (f : Frame W p L) (hj : jInv W ≠ 0) (hj' : jInv W ≠ 1728)
    (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (τ : ℂ ≃+* ℂ) (hτ : ∀ x, τ (f.ι x) = f.ι (s x))
    {Λ₁ Λ₂ : PeriodPair} {c₁ c₂ : ℂ} (cardInProof_133 : CorollariesCondition_2 (W.map (f.ι.comp a)) Λ₁) (hc₁ : c₁ ≠ 0)
    (hLatticeIff_5 : ∀ z, z ∈ Λ₁.lattice ↔ ∃ ω ∈ (periodPair_3 (f.τ a)).lattice, z = c₁ * ω)
    (cardInProof_135 : CorollariesCondition_2 (W.map (f.ι.comp ((s : L →+* L).comp a))) Λ₂) (hc₂ : c₂ ≠ 0)
    (hLatticeIff_3 : ∀ z, z ∈ Λ₂.lattice ↔ ∃ ω ∈ (periodPair_3 (f.τ ((s : L →+* L).comp a))).lattice, z = c₂ * ω)
    (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp ((s : L →+* L).comp a))) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
      toAffinePoint_11 (τ : ℂ →+* ℂ) h (toAffinePoint_3 (W.map (f.ι.comp a)) Λ₁ (c₁ * elimCexp p v (f.τ a))) =
        toAffinePoint_3 (W.map (f.ι.comp ((s : L →+* L).comp a))) Λ₂
          (c₂ * elimCexp p ((ε • f.S s a) *ᵥ v) (f.τ ((s : L →+* L).comp a))) := by
  set b := (s : L →+* L).comp a
  set Wa := W.map (f.ι.comp a)
  set submoduleInProof_29 := W.map (f.ι.comp b) with hsizeInProof_2
  have hF := derivWeierstrassPDerivWeierstrass
  obtain ⟨e₁, he₁, hLattice_10⟩ := zModEqElimCexp (f.τ a) p cardInProof_133 hc₁ hLatticeIff_5
  obtain ⟨e₂, he₂, hLattice_13⟩ := zModEqElimCexp (f.τ b) p cardInProof_135 hc₂ hLatticeIff_3
  have hΔ : W.Δ ≠ 0 := fun h₀ => hj (by simp [jInv, h₀])
  have h₄ : W.c₄ ≠ 0 := fun h₀ => hj (by simp [jInv, h₀])
  have h₆ : W.c₆ ≠ 0 := fun h₀ => hj' (by
    rw [jInv, div_eq_iff hΔ]
    linear_combination (-1 : F) * W.c_relation + W.c₆ * h₀)
  have hK : submoduleInProof_29.c₄ * submoduleInProof_29.c₆ / submoduleInProof_29.Δ ≠ 0 := by
    rw [hsizeInProof_2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
    exact div_ne_zero (mul_ne_zero ((map_ne_zero _).2 h₄) ((map_ne_zero _).2 h₆))
      ((map_ne_zero _).2 hΔ)
  have hdetImpl : (f.S s a).det ≠ 0 := by
    intro h₀
    have h₁ := f.det s a
    rw [h₀, ZMod.val_zero, pow_zero] at h₁
    exact f.root.ne_one (Fact.out : p.Prime).one_lt (s.injective (h₁.trans (map_one s).symm))
  have hX : ∀ v, (τ : ℂ →+* ℂ) (weierstrassPInProof Wa Λ₁ (c₁ * elimCexp p v (f.τ a))) =
      weierstrassPInProof submoduleInProof_29 Λ₂ (c₂ * elimCexp p (f.S s a *ᵥ v) (f.τ b)) := by
    intro v
    have key : τ (periodPair_2 0 p v (f.τ a)) = periodPair_2 0 p (f.S s a *ᵥ v) (f.τ b) := by
      rw [← f.hPeriodPairIdentity, hτ, f.repIdentity_3, f.hPeriodPairIdentity]
    rw [elimCexpIdentity_6 p cardInProof_133 hc₁ hLatticeIff_5 v,
      elimCexpIdentity_6 p cardInProof_135 hc₂ hLatticeIff_3 (f.S s a *ᵥ v)] at key
    have hc₄ : τ Wa.c₄ = submoduleInProof_29.c₄ := by rw [← h]; exact (WeierstrassCurve.map_c₄ Wa (τ : ℂ →+* ℂ)).symm
    have hValueNeZero_19 : τ Wa.c₆ = submoduleInProof_29.c₆ := by rw [← h]; exact (WeierstrassCurve.map_c₆ Wa (τ : ℂ →+* ℂ)).symm
    have hd : τ Wa.Δ = submoduleInProof_29.Δ := by rw [← h]; exact (WeierstrassCurve.map_Δ Wa (τ : ℂ →+* ℂ)).symm
    have hb₂ : τ Wa.b₂ = submoduleInProof_29.b₂ := by rw [← h]; exact (WeierstrassCurve.map_b₂ Wa (τ : ℂ →+* ℂ)).symm
    simp only [map_mul, map_div₀, map_add, map_ofNat, hc₄, hValueNeZero_19, hd, hb₂] at key
    exact add_right_cancel (mul_left_cancel₀ hK key)
  have hpmImpl : ∀ v, matrixZMod_9 e₁ e₂ (toAffinePoint_11 (τ : ℂ →+* ℂ) h) *ᵥ v = f.S s a *ᵥ v ∨
      matrixZMod_9 e₁ e₂ (toAffinePoint_11 (τ : ℂ →+* ℂ) h) *ᵥ v = -(f.S s a *ᵥ v) := by
    intro v
    by_cases hvImpl : v = 0
    · left
      simp [hvImpl]
    refine Or.imp (fun e => he₂.1 e) (fun e => he₂.1 e) ?_
    rw [matrixZModIdentity_8 he₂, map_neg, hLattice_10, hLattice_13]
    have hza : c₁ * elimCexp p v (f.τ a) ∉ Λ₁.lattice := by
      rw [← latticeIff_2 hF cardInProof_133, ← hLattice_10]
      exact fun h₀ => hvImpl (he₁.1 (h₀.trans (map_zero e₁).symm))
    have hzb : c₂ * elimCexp p (f.S s a *ᵥ v) (f.τ b) ∉ Λ₂.lattice := by
      rw [← latticeIff_2 hF cardInProof_135, ← hLattice_13]
      exact fun h₀ => hvImpl (eq_zero_of_mulVec_eq_zero hdetImpl (he₂.1 (h₀.trans (map_zero e₂).symm)))
    obtain ⟨hna, hPa⟩ := existsToAffineNonsingular_2 hF cardInProof_133 hza
    obtain ⟨hnb, hPb⟩ := existsToAffineNonsingular_2 hF cardInProof_135 hzb
    obtain ⟨h', hmapImpl⟩ := existsToAffineNonsingular (τ : ℂ →+* ℂ) h hna
    rw [hPa, hPb, hmapImpl, Point.neg_some]
    rcases Y_eq_of_X_eq h'.1 hnb.1 (hX v) with hy | hy
    · left
      simp only [Point.some.injEq]
      exact ⟨hX v, hy⟩
    · right
      simp only [Point.some.injEq]
      exact ⟨hX v, hy⟩
  obtain ⟨U, hU, hMU⟩ := zModCard p {1, -1} (matrixZMod_9 e₁ e₂
      (toAffinePoint_11 (τ : ℂ →+* ℂ) h)) (f.S s a) (by omega) (Finset.card_le_two.trans (by norm_num))
    fun v => (hpmImpl v).elim (fun e => ⟨1, by simp, by simpa using e⟩)
      (fun e => ⟨-1, by simp, by simpa [neg_mulVec] using e⟩)
  have hε : ∀ ε : ZMod p, U = ε • 1 → ∀ v,
      toAffinePoint_11 (τ : ℂ →+* ℂ) h (toAffinePoint_3 Wa Λ₁ (c₁ * elimCexp p v (f.τ a))) =
        toAffinePoint_3 submoduleInProof_29 Λ₂ (c₂ * elimCexp p ((ε • f.S s a) *ᵥ v) (f.τ b)) := by
    intro ε hεU v
    rw [← hLattice_10, ← hLattice_13, ← matrixZModIdentity_8 he₂, hMU, hεU, smul_mul_assoc, one_mul]
  rcases Finset.mem_insert.1 hU with hU | hU
  · exact ⟨1, Or.inl rfl, hε 1 (by rw [hU, one_smul])⟩
  · exact ⟨-1, Or.inr rfl, hε (-1) (by rw [Finset.mem_singleton.1 hU, neg_one_smul])⟩

end Corollaries.LargeModPImage
