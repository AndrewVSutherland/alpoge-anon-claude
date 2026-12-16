module
public import P.ThetaNullHeights.GradedReductionModels.Depth
public import P.ThetaNullHeights.GradedReductionModels.RenameEquivIsWeightedHomogeneousOne

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial PDerivationLifts.OnBaseAlgebraMapEqInlTheory

theorem coneGtRename {p : ℕ} [Fact p.Prime] {k D : Type} [Field k]
    (x : D → Pt p (coneInProof_35.θ ⊕ coneInProof_35.η) k) (g w : ℕ)
    (hx : ∀ j, (x j (.inl ())).coeff 0 ^ w ≠ 0) :
    coneInProof_35.PrimeDepthHomogeneousRootData x g w fun _ => rename (depthInProof_2 coneInProof_35) (X (.inl ()) ^ w) where
  homogeneous _ := renameGtExpBound p <| by
    simpa [Cone.expBound] using (isWeightedHomogeneous_X k coneInProof_35.expBound (.inl ())).pow w
  factorialBound_2 _ := by
    refine le_trans (Finset.sup_le fun d hd => ?_) (Nat.zero_le g)
    exact (renameGt _ (mem_support_iff.mp hd)).le
  exists_ne_zero j := ⟨(), (depthEqAeval (𝒞 := coneInProof_35) (x j) _).trans_ne (by
    simpa only [map_pow, aeval_X] using hx j)⟩
  cross _ _ _ _ _ _ _ := rfl
  scale _ _ _ y _ _ t ht := by
    refine (depthEqAeval (𝒞 := coneInProof_35) _ _).trans
      (Eq.trans ?_ (depthEqAeval (𝒞 := coneInProof_35) y _).symm)
    simp only [coeffIdentity_37 ht]

theorem coneInProof_43 : coneInProof_35.CardEqnCondition 1 := by
  have honeImpl : ∀ a, |(1 : MvPolynomial (coneInProof_35.θ ⊕ coneInProof_35.η) ℤ).coeff a| ≤ ((1 : ℕ) : ℤ) := by
    intro a
    rw [coeff_one]
    split_ifs <;> simp
  refine ⟨∅, Empty.elim, by simp, by simp, by simp, fun y => y.elim, by simp, by simp, by simp,
    by simp, fun y => y.elim, by simp, fun _ => ⟨by simp, honeImpl⟩, fun _ => ⟨by simp, honeImpl⟩,
    fun _ i => by simp⟩

theorem coneGtZero (g : ℕ) : coneInProof_35.PrimeSubfieldCondition_5 g 0 0 fun _ => 0 := by
  intro d p _ _ x _
  have h := coneGtRename x g 0 (by simp)
  exact ⟨_, fun f => ⟨by simpa using h.homogeneous f, by simp, h.factorialBound_2 f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

theorem notCone (g : ℕ) (p₀ : ℕ → ℕ) :
    ¬ coneInProof_35.PrimeSubfieldCondition_5 g 0 1 p₀ := by
  intro h
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (p₀ 1 + 1)
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨P, hP, hNeInProof, -⟩ := h 1 p hp (fun _ _ => 0)
    fun _ => ⟨fun G hG => by rw [Ideal.mem_bot.1 hG, map_zero], (), by simp⟩
  obtain ⟨f, hf⟩ := hNeInProof 0
  refine hf ?_
  have h0 : (P f).coeff 0 = 0 := by
    by_contra hc
    simpa using (hP f).1 hc
  have hz : (fun v : elimInr coneInProof_35.depth =>
      (0 : WittVector p (ResidueGeometry.PrimeFieldClosure p)).coeff v.1.2) = fun _ => 0 := by
    funext v
    simp
  rw [ev, hz, aeval_zero', constantCoeff_eq, h0, map_zero]

end Arithmetic.AbelianHeights.ExplicitInequalitiesImpl
