import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.HasDerivAtGtInr

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixCarrier g}

theorem FromBlocksDetCondition.ackMembership : FromBlocksDetCondition 1 (1 : Matrix (IsRightCarrier g) (IsRightCarrier g) ℂ) := by
  exact ⟨0, 1, 0, 1, by rw [fromBlocks_one, fromBlocks_one], by simp, by simp⟩

theorem FromBlocksDetCondition.mul {c d : ℂ} {A B : Matrix (IsRightCarrier g) (IsRightCarrier g) ℂ} (hA : FromBlocksDetCondition c A)
    (hB : FromBlocksDetCondition d B) : FromBlocksDetCondition (c * d) (A * B) := by
  obtain ⟨X, A, Y, Z, rfl, hA, hZImpl⟩ := hA
  obtain ⟨X', A', Y', Z', rfl, hA', hZ'⟩ := hB
  refine ⟨X' + X * A', A * A', fromBlocks 1 X 0 A * Y' + Y * Z', Z * Z', ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rfl
  · rw [det_mul, mul_pow, mul_pow, hA, hA']
  · rw [det_mul, mul_pow, mul_pow, hZImpl, hZ']

private theorem termIdentity_3 (h : subringMvPolynomial Ω) (e : Bool) (z : Fin g → ℂ) (b : V (Fin g))
    (B : Matrix (IsRightCarrier g) (IsRightCarrier g) ℂ) (t : IsRightCarrier g) : (inlInrTerm e Ω z b ᵥ* B) t =
      ∑' l, (inlInr_13 e (mvPolynomialPolynomial_4 b l) ᵥ* B) t * (ex (2 * (mvPolynomialPolynomial_4 b l ⬝ᵥ z)) * term Ω b l) := by
  rw [vecMul, dotProduct]
  simp only [inlInrTerm, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun s _ => (summableGtTerm_2 h.2 e z b s).of_norm.mul_right _]
  refine tsum_congr fun l => ?_
  change _ = (∑ s, inlInr_13 e (mvPolynomialPolynomial_4 b l) s * B s t) * _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => mul_right_comm _ _ _

theorem dNeSym (h : subringMvPolynomial Ω) (z : Fin g → ℂ) (a : V (Fin g)) : ∃ (d : ℂ) (B : Matrix _ _ ℂ), d ≠ 0 ∧
    FromBlocksDetCondition 1 B ∧ ∀ b, inlInrTerm false Ω 0 b = inlInrTerm false Ω 0 b ᵥ* B ∧
      inlInrTerm true Ω (z + mapsToIdentity Ω a) b = (d * ex (sym b a)) • inlInrTerm true Ω z (a + b) ᵥ* B := by
  let α := ofRealIdentity a.1
  let B : Matrix (IsRightCarrier g) (IsRightCarrier g) ℂ := fromBlocks
    (fromBlocks 1 (of fun e j => if e then -α j else 0) 0 1)
    (of fun r p => r.elim (fun e => if e then α p.1.1 * α p.1.2 else 0) fun j =>
      -(if j = p.1.1 then α p.1.2 else 0) - if j = p.1.2 then α p.1.1 else 0) 0 1
  have h₁ : ∀ x, inlInr_13 false x ᵥ* B = inlInr_13 false x := fun x => by
    funext t
    rcases t with (_ | _) | j | p <;> simp [B, vecMul, dotProduct, inlInr_13, one_apply]
  have h₂ : ∀ x, inlInr_13 true (α + x) ᵥ* B = inlInr_13 true x := fun x => by
    funext t
    rcases t with (e | j) | p
    · cases e <;> simp [B, vecMul, dotProduct, inlInr_13]
    · simp [B, vecMul, dotProduct, inlInr_13, one_apply]
    · simp [B, vecMul, dotProduct, inlInr_13, one_apply, mul_sub]
      ring
  refine ⟨ex (-(α ⬝ᵥ mapsToIdentity Ω a) - 2 * (α ⬝ᵥ z)), B, valueNeZero_7 _, ⟨_, _, _, _, rfl, by simp, by simp⟩,
    fun b => ⟨funext fun t => ?_, funext fun t => ?_⟩⟩
  · simp only [termIdentity_3 h, h₁, inlInrTerm]
  · rw [Pi.smul_apply, termIdentity_3 h, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have e₁ : mvPolynomialPolynomial_4 (a + b) l = α + mvPolynomialPolynomial_4 b l := funext fun i => by simp [mvPolynomialPolynomial_4, ofRealIdentity, α]; ring
    have e₂ : ex (2 * (mvPolynomialPolynomial_4 b l ⬝ᵥ (z + mapsToIdentity Ω a))) = ex (-(α ⬝ᵥ mapsToIdentity Ω a) - 2 * (α ⬝ᵥ z)) *
        ex (2 * ((α + mvPolynomialPolynomial_4 b l) ⬝ᵥ z)) * (ex (α ⬝ᵥ mapsToIdentity Ω a) * ex (2 * (mvPolynomialPolynomial_4 b l ⬝ᵥ mapsToIdentity Ω a))) := by
      simp only [← addEqMul_2, add_dotProduct, dotProduct_add]
      congr 1
      ring
    rw [e₁, h₂, e₂]
    linear_combination (-(inlInr_13 true (mvPolynomialPolynomial_4 b l) t * ex (-(α ⬝ᵥ mapsToIdentity Ω a) - 2 * (α ⬝ᵥ z)) *
      ex (2 * ((α + mvPolynomialPolynomial_4 b l) ⬝ᵥ z)))) * symEqTerm h.1 b a l

theorem SymMapSymSymMapData.MatrixDetCondition_2.symIdentity_26 {W : Matrix (Fin g) (Fin g) ℂ} {T : SymMapSymSymMapData (Fin g)} {κ : ℂ}
    (h : T.MatrixDetCondition_2 Ω W κ) (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hW : subringMvPolynomial W) : ∃ B, FromBlocksDetCondition κ B ∧ ∀ e c, inlInrTerm e Ω 0 c =
      (κ * ex (sym (nNeValuation 2 T.mulMemOfReal) (T.map c))) • inlInrTerm e W 0 (T.map c + nNeValuation 2 T.mulMemOfReal) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨Z, hZImpl, hq⟩ := mulEqSum_2 A
  choose δ hδ using h.termIdentity mvPowerSeriesPderiv hW hper
  refine ⟨_, ⟨0, A, of fun r p => r.elim (fun _ => δ p.1.1 p.1.2) fun _ => 0, Z, rfl, hA, ?_⟩,
    fun e c => funext fun t => ?_⟩
  · rw [hZImpl, pow_right_comm, hA, pow_mul]
  have null : ∀ {U : Matrix (Fin g) (Fin g) ℂ}, subringMvPolynomial U → ∀ b, ∑' l, term U b l = intermediateFieldInProof U b := fun hU b => by
    simp [← intermediateFieldIdentity_3 hU.1, elimIdentity_2]
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e' | j) | p
  · cases e <;> cases e' <;>
      simp [vecMul, dotProduct, inlInrTerm, inlInr_13, oneIdentity_14, null mvPowerSeriesPderiv, null hW, h.2.2 c, algebraicIndependentEqZero, mul_assoc]
  · cases e
    · simp [vecMul, dotProduct, inlInrTerm, inlInr_13]
    · simpa [vecMul, dotProduct, inlInrTerm, inlInr_13, oneIdentity_14, elimIdentity_2] using h.symIdentity_33 mvPowerSeriesPderiv hW hper c j
  · have s₁ := (summableGtProd hW.2 (T.map c + nNeValuation 2 T.mulMemOfReal) []).of_norm.mul_left (δ p.1.1 p.1.2)
    have s₂ := summable_sum (s := Finset.univ) fun (q : arithmeticAbelianHeights g) _ =>
      (summableGtProd hW.2 (T.map c + nNeValuation 2 T.mulMemOfReal) [q.1.1, q.1.2]).of_norm.mul_left (Z q p)
    have e₁ := hδ p.1.1 p.1.2 c _ rfl
    rw [← null hW, mul_comm _ (δ _ _), ← tsum_mul_left, ← Summable.tsum_add (by simpa using s₁)
      (s₂.congr fun l => by
        rw [hq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by simp only [List.map, List.prod_cons, List.prod_nil]; ring)] at e₁
    rw [termIdentity_3 hW]
    simp only [inlInrTerm, inlInr_13, dotProduct_zero, mul_zero, oneIdentity_14, one_mul, e₁, ← add_mul, hq]
    congr 1
    refine tsum_congr fun l => ?_
    cases e <;> simp [vecMul, dotProduct, inlInr_13]

end ExplicitAbelianVarieties
