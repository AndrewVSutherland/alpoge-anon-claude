import P.EffectiveAbelianVarieties.ThetaValueHeights.LatticeAction

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization Matrix SubgroupRingAutMatrixActionData

namespace RealConditionCondition

variable {g k r m : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ}

noncomputable def finsuppMembership (X : SubgroupRingAutMatrixActionData g k Γ) (r : ℕ) (b : toLexInProof (Fin g) (r * k)) : V (Fin g) → ℂ :=
  open Classical in if VectorCondition X.lattice r (natDegreeEqEval b) then isOfFinOrderEqValuationIdentity X.Ω r (natDegreeEqEval b) else 0

theorem latticeFinsuppMembership (hr : Even r) (b : toLexInProof (Fin g) (r * k)) :
    ActionCondition X.Ω X.lattice (r ^ 2) (finsuppMembership X r b) := by
  unfold finsuppMembership
  split_ifs with h
  · exact latticeInProof hr h
  · exact (submoduleInProof_79 X.Ω X.lattice (r ^ 2)).zero_mem

theorem finsuppMembershipIdentity_3 (r₀ : r ≠ 0) (hr : Even r) (F : submoduleInProof_79 X.Ω X.lattice (r ^ 2)) :
    ∃ c : toLexInProof (Fin g) (r * k) → ℂ, F = ∑ b, c b • (⟨finsuppMembership X r b, latticeFinsuppMembership hr b⟩ : submoduleInProof_79 _ _ _) := by
  obtain ⟨c, hc, sum, -⟩ := powEqSum r₀ hr F.2
  refine ⟨c, Subtype.ext (sum.trans ?_)⟩
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Submodule.coe_smul]
  show _ = c b • finsuppMembership X r b
  unfold finsuppMembership
  split_ifs with d
  · rfl
  · rw [hc b d, zero_smul, zero_smul]

theorem aevalIdentity_40 (r₀ : r ≠ 0) (hr : Even r) (x : V (Fin g)) :
    ∃ F, ActionCondition X.Ω X.lattice (r ^ 2) F ∧ F x ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (valuationIdentityNeZero X.pNeEval hr r₀ ((r : ℝ) • x))
  let w : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => (b.1 i : ℤ), fun i => (b.2 i : ℤ))
  let t : ZmultiplesCarrier (Fin g) := (r : ℚ)⁻¹ • zmultiplesCarrier w
  have ht : VectorCondition X.lattice r t := fun l hl => by
    obtain ⟨z, hz⟩ := zIdentity_9 (submoduleMembership_12 w) (X.le hl)
    refine ⟨z, ?_⟩
    rw [← hz, ← mulIdentity_53, aIdentity_9 r₀]
  have hLattice_8 : existsEncArr t = mvPolynomialEqAeval b := by
    ext i <;> simp [t, w, existsEncArr, mvPolynomialEqAeval, zmultiplesCarrier, div_eq_inv_mul]
  refine ⟨isOfFinOrderEqValuationIdentity X.Ω r t, latticeInProof hr ht, ?_⟩
  rw [isOfFinOrderEqValuationIdentity, hLattice_8]
  rwa [valuationIdentityEqIntermediate X.pNeEval] at hb

theorem sumIdentity_508 {ρ : Γ →* AddMonoid.End (submoduleInProof_79 X.Ω X.lattice (r ^ 2))}
    (hρ : ∀ σ (c : ℂ) F, ρ σ (c • F) = σ.1 c • ρ σ F) {ι : Type} [Fintype ι]
    {G : ι → submoduleInProof_79 X.Ω X.lattice (r ^ 2)} (hG : ∀ F, ∃ c : ι → ℂ, F = ∑ i, c i • G i) (σ : Γ)
    (F : submoduleInProof_79 X.Ω X.lattice (r ^ 2)) : ∃ c : ι → ℂ, F = ∑ i, c i • ρ σ (G i) := by
  obtain ⟨c, hc⟩ := hG (ρ σ⁻¹ F)
  refine ⟨fun i => σ.1 (c i), ?_⟩
  have e : F = ρ σ (ρ σ⁻¹ F) := by
    change F = (ρ σ * ρ σ⁻¹) F
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [e, hc, map_sum]
  simp only [hρ]

variable {σ : Γ} {ψ ψ' : Fin m → V (Fin g) → ℂ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {D C : Matrix (Fin m) (Fin m) ℂ}

theorem mulIdentity_1423 (E : AddSubgroupDifferentiableData f Λ) (hΛ : ∀ a, mapsToIdentity X.Ω a ∈ Λ ↔ a ∈ X.addSubgroupInProof_3)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (mapsToIdentity X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ : ∀ j, ActionCondition X.Ω X.lattice (16 ^ 2) (ψ j)) (hψ' : ∀ j, ActionCondition X.Ω X.lattice (16 ^ 2) (ψ' j))
    (actionInProof_13 : ∀ j, ActionCondition_2 σ.1 (X.action σ) (ψ j) (ψ' j)) (r₀ : r ≠ 0) (hr : Even r) (a : V (Fin g)) :
    ∃ u, (∃ c : ℂ, (fun j => σ.1 (ψ j a)) = c • (ψ' · u)) ∧ ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F F',
      ActionCondition X.Ω X.lattice (r ^ 2) F → ActionCondition X.Ω X.lattice (r ^ 2) F' →
        ActionCondition_2 σ.1 (X.action σ) F F' → σ.1 (F a) = κ * F' u := by
  obtain ⟨ρ, hSmoothIdentity, hρ⟩ := X.actionIdentity r₀ hr
  let G : toLexInProof (Fin g) (r * k) → submoduleInProof_79 X.Ω X.lattice (r ^ 2) := fun b => ⟨finsuppMembership X r b, latticeFinsuppMembership hr b⟩
  have span : ∀ F, ∃ c : toLexInProof (Fin g) (r * k) → ℂ, F = ∑ b, c b • G b := finsuppMembershipIdentity_3 r₀ hr
  have hSumIdentityIdentity_2 := sumIdentity_508 hρ span σ
  have val {ι : Type} [Fintype ι] {H : submoduleInProof_79 X.Ω X.lattice (r ^ 2)} {c : ι → ℂ}
      {K : ι → submoduleInProof_79 X.Ω X.lattice (r ^ 2)} (h : H = ∑ i, c i • K i) (x : V (Fin g)) :
      H.1 x = ∑ i, c i * (K i).1 x := by
    rw [h, Submodule.coe_sum]
    simp [Finset.sum_apply]
  have ne' : ∀ x, ∃ b, (ρ σ (G b)).1 x ≠ 0 := fun x => by
    obtain ⟨F, hF, subgroupRingAut⟩ := aevalIdentity_40 r₀ hr x
    obtain ⟨c, hc⟩ := hSumIdentityIdentity_2 ⟨F, hF⟩
    by_contra! h
    exact subgroupRingAut (by simpa [h] using val hc x)
  obtain ⟨b₀, hb₀⟩ : ∃ b, (G b).1 a ≠ 0 := by
    obtain ⟨F, hF, subgroupRingAut⟩ := aevalIdentity_40 r₀ hr a
    obtain ⟨c, hc⟩ := span ⟨F, hF⟩
    by_contra! h
    exact subgroupRingAut (by simpa [h] using val hc a)
  obtain ⟨u, c, hc⟩ := mvPolynomialIdentity_10 (Φ := fun b => (G b).1) (Φ' := fun b => (ρ σ (G b)).1) E hΛ hκ hD hC hψ hψ' actionInProof_13
    (fun b => (G b).2) (fun b => (ρ σ (G b)).2) (fun b => hSmoothIdentity σ (G b)) ne' a
  obtain ⟨j₀, hMulLeAdd⟩ : ∃ j, ψ j a ≠ 0 := by
    obtain ⟨κ, infinitePlaceInProof, e⟩ := hκ a
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (E.ne_zero (mapsToIdentity X.Ω a))
    refine ⟨j, ?_⟩
    rw [show ψ j a = (κ • f (mapsToIdentity X.Ω a)) j from congrFun e j, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero infinitePlaceInProof hj
  have hLattice_7 : σ.1 (ψ j₀ a) ≠ 0 := by simpa using hMulLeAdd
  have equivPerm_18 : σ.1 ((G b₀).1 a) ≠ 0 := by simpa using hb₀
  refine ⟨u, ⟨c * (ρ σ (G b₀)).1 u / σ.1 ((G b₀).1 a), funext fun j => ?_⟩, c * ψ' j₀ u / σ.1 (ψ j₀ a), ?_,
    fun F F' hF hF' cF => ?_⟩
  · have := hc j b₀
    rw [map_mul] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  · intro o
    have := hc j₀ b₀
    rw [map_mul] at this
    rcases div_eq_zero_iff.1 o with o | o
    · exact mul_ne_zero hLattice_7 equivPerm_18 (by rw [this, ← mul_assoc, o, zero_mul])
    · exact hLattice_7 o
  · obtain ⟨d, hd⟩ := span ⟨F, hF⟩
    have e₁ : F' = (ρ σ ⟨F, hF⟩).1 := fIdentity_6 hF' (ρ σ ⟨F, hF⟩).2 cF (hSmoothIdentity σ ⟨F, hF⟩)
    have e₂ : ρ σ ⟨F, hF⟩ = ∑ b, σ.1 (d b) • ρ σ (G b) := by
      rw [hd, map_sum]
      simp only [hρ]
    rw [e₁, val e₂ u, show F a = _ from val hd a, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hc j₀ b
    rw [map_mul] at this
    rw [map_mul]
    field_simp
    linear_combination σ.1 (d b) * this

end RealConditionCondition

open RealConditionCondition in
theorem spanMemMap : SubmoduleSpanCondition_11 → RealConditionCondition := by
  intro hE g k Γ X σ a
  obtain ⟨m, ψ, f, Λ, span, E, hΛ, hκ⟩ := hE g k Γ X
  obtain ⟨ρ, hSmoothIdentity, hρ⟩ := X.actionIdentity (r := 16) (by norm_num) (by decide)
  have mem (j) : ψ j ∈ submoduleInProof_79 X.Ω X.lattice (16 ^ 2) := by
    rw [← span]
    exact Submodule.subset_span ⟨j, rfl⟩
  let Ψ : Fin m → submoduleInProof_79 X.Ω X.lattice (16 ^ 2) := fun j => ⟨ψ j, mem j⟩
  have hSumIdentity_68 : ∀ F, ∃ c : Fin m → ℂ, F = ∑ j, c j • Ψ j := fun F => by
    have : F.1 ∈ Submodule.span ℂ (Set.range ψ) := by
      rw [span]
      exact F.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
    exact ⟨c, Subtype.ext (by rw [Submodule.coe_sum]; simpa [Ψ] using hc.symm)⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin m) (Fin m) ℂ, ∀ x, (fun j => (ρ σ (Ψ j)).1 x) = D *ᵥ (ψ · x) := by
    choose D hD using fun j => hSumIdentity_68 (ρ σ (Ψ j))
    refine ⟨Matrix.of D, fun x => funext fun j => ?_⟩
    have := congrArg (fun F : submoduleInProof_79 X.Ω X.lattice (16 ^ 2) => F.1 x) (hD j)
    simpa [mulVec, dotProduct, Finset.sum_apply, Ψ] using this
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin m) (Fin m) ℂ, ∀ x, (ψ · x) = C *ᵥ (fun j => (ρ σ (Ψ j)).1 x) := by
    choose C hC using fun j => sumIdentity_508 hρ hSumIdentity_68 σ (Ψ j)
    refine ⟨Matrix.of C, fun x => funext fun j => ?_⟩
    have := congrArg (fun F : submoduleInProof_79 X.Ω X.lattice (16 ^ 2) => F.1 x) (hC j)
    simpa [mulVec, dotProduct, Finset.sum_apply, Ψ] using this
  have step (r : ℕ) (r₀ : r ≠ 0) (hr : Even r) := mulIdentity_1423 (ψ' := fun j => (ρ σ (Ψ j)).1) E hΛ hκ hD hC
    mem (fun j => (ρ σ (Ψ j)).2) (fun j => hSmoothIdentity σ (Ψ j)) r₀ hr a
  obtain ⟨u₀, ⟨c₀, hc₀⟩, -⟩ := step 2 two_ne_zero even_two
  refine ⟨u₀, fun r r₀ hr => ?_⟩
  obtain ⟨u, ⟨c, hc⟩, κ, infinitePlaceInProof, hNNRealIdentity_3⟩ := step r r₀ hr
  have algebraMapDistinct_2 : c ≠ 0 := by
    rintro rfl
    obtain ⟨κ', hLattice_11, e⟩ := hκ a
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (E.ne_zero (mapsToIdentity X.Ω a))
    have h₁ := congrFun hc j
    have h₂ := congrFun e j
    simp only [Pi.smul_apply, smul_eq_mul, zero_mul] at h₁ h₂
    have h₃ : ψ j a = 0 := by simpa using h₁
    rw [h₂] at h₃
    exact mul_ne_zero hLattice_11 hj h₃
  have hAddSubgroupIdentity_7 : u - u₀ ∈ X.addSubgroupInProof_3 := subMemAddSubgroup_2 E hΛ hκ hD hC algebraMapDistinct_2 (hc.symm.trans hc₀)
  obtain ⟨l, hl, el⟩ := SubgroupRingAutMatrixActionData.latticeIff.1 hAddSubgroupIdentity_7
  obtain ⟨e, e₀, he⟩ := RealConditionCondition.addEqMul_38 (X := X) (r ^ 2) hl u₀
  refine ⟨κ * e, mul_ne_zero infinitePlaceInProof e₀, fun F F' hF hF' cF => ?_⟩
  rw [hNNRealIdentity_3 F F' hF hF' cF, show u = u₀ + existsEncArr l by rw [el]; abel, he F' hF', mul_assoc]

end ExplicitAbelianVarieties.ThetaHeights
