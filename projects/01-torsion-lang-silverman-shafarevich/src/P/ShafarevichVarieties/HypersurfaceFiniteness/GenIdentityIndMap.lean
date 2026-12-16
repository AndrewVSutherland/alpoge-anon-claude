import P.ShafarevichVarieties.HypersurfaceFiniteness.ExplicitBounds
import P.ShafarevichVarieties.HypersurfaceFiniteness.Forms

open MvPolynomial Arithmetic Arithmetic.V.SchemeSetting Arithmetic.Hyperbolic

namespace SmoothHypersurfaces

theorem finitePlaceLeHeight.ringHomBound (coeffIffRange : CoeffEvalCondition) {K : Type} [Field K] [CharZero K] {p m : ℕ} {τ : Fin p → K} {f : K} {Y : Model ℚ K} {Δ : BombieriLang.ModelCountSizeEqnData Y} {j : Fin Δ.count}
    {U : ValuationSubring K → Prop} (finsuppStrictBound : Δ.weight j = 0) (alt : ∀ O, Over ℚ O → U O ∨ ∃ w, Δ.GroundMvPolynomialMonicDownData O j w ∧ O.valuation w < 1) (p0 : 0 < p)
    (ind : AlgebraicIndependent ℚ τ) (pairIdentity : f ≠ 0) (fr : ∀ O, Over ℚ O → ∃ ρ, Frame ℚ O {z | U O → O.valuation z = 1} τ ρ ∧ ∀ i, f * ackMembership τ i * ρ ^ m ∈ O) :
    Δ.IndependentRatiosValuationSubring m τ fun i => f * ackMembership τ i := by
  refine ⟨p0, (coeffIffRange ℚ K p m τ f).1 ind pairIdentity, fun i O o => ?_⟩
  obtain ⟨ρ, a, b⟩ := fr O o
  obtain ⟨t, c, z, c1, z1Impl, e⟩ := (coeffIffRange ℚ K p m τ (f * ackMembership τ i)).2 O _ ρ o a (b i)
  have l : ∀ a, O.valuation (c a) ^ Δ.level ≤ 1 := fun a => pow_le_one' ((O.valuation_le_one_iff _).2 (c1 a)) _
  rcases alt O o with g | g
  · exact ⟨t, c, z, fun _ _ _ => none, fun a e i => (z1Impl a e i).2 g, fun a => (l a).trans_eq (by simp), e⟩
  · exact ⟨t, c, z, fun _ _ _ => some j, fun _ _ _ => Or.inr ⟨finsuppStrictBound, g⟩, fun a => (l a).trans_eq (by simp [finsuppStrictBound]), e⟩

theorem genIdentityIndMap : BombieriLang.NumberFieldModelCondition_4 → CoeffEvalCondition → CharZeroMvPolynomialCondition_26 → CharZeroMvPolynomialCondition_9 := by
  intro baseSuppIdentity coeffIffRange rangeLeStar K ι _ _ _ s p m x ψ τ f genIdentity castAddEqEval ind pairIdentity fr
  rcases p.eq_zero_or_pos with rfl | p0
  · exact ⟨1, fun a => a.elim0, by simp, fun a => a.elim0, fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ a => a.elim0⟩⟩
  obtain ⟨Y, Δ, j, π, hAlgebraMapNeZero_2, hπ, finsuppStrictBound, alt, -, supportLeLog⟩ := rangeLeStar K ι s x ψ genIdentity castAddEqEval
  obtain ⟨e, q, c, c0, hq⟩ := finitePlaceLeHeight.formsImpl Y.x_zero Y.adjoin_x fun i => f * ackMembership τ i
  obtain ⟨G, g, -, g0Impl, h⟩ := baseSuppIdentity ℚ K Y Δ p m e τ _ q c (finitePlaceLeHeight.ringHomBound coeffIffRange finsuppStrictBound alt p0 ind pairIdentity fr) hq 1 one_pos
  obtain ⟨u, w, u0, hw, t⟩ := finitePlaceLeHeight.pull hAlgebraMapNeZero_2 hπ c0 pairIdentity (fun i => (hq i).2) g0Impl
  refine ⟨u, w, u0, hw, fun r => ?_⟩
  obtain ⟨C, h⟩ := h r
  refine ⟨2 * m * r + |C|, fun F _ _ y N hr inlInr_2 on n good a => ?_⟩
  obtain ⟨t1, t2, t3Impl, -, ltOfLeOfNeSubAddCancel⟩ := t F y _ rfl on n
  have b := supportLeLog F y N inlInr_2 on good
  rw [hr] at b
  rw [ltOfLeOfNeSubAddCancel]
  exact finitePlaceLeHeight.bound (h F hr _ ⟨t1, fun P _ _ => t2 P⟩ t3Impl) b a

end SmoothHypersurfaces
