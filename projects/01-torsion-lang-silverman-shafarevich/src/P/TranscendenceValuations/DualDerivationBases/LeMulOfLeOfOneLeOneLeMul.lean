import P.TranscendenceValuations.DualDerivationBases.RepDistinct
set_option autoImplicit false

namespace UniformBoundedness.MatrixMvPolynomialCondition_3
open MvPolynomial IntermediateField Filter ValuationHeightToolkit FunctionFieldHeights ENNReal
noncomputable section
variable {σ : UltrafilterTendstoAtTopRepData}

theorem gamNeTop_3 {S : Set σ.Q} (h : ∀ a ∈ S, σ.gam ![1, a] ≠ ⊤) {a : σ.Q} (ha : a ∈ adjoin ℚ S) : σ.gam ![1, a] ≠ ⊤ := by
  have k : ∀ {a b c g : σ.Q}, σ.gam ![1, a] ≠ ⊤ → σ.gam ![1, b] ≠ ⊤ → g ≠ 0 → (∀ O : ValuationSubring σ.Q,
      O.valuation g * max 1 (O.valuation c) ≤ max 1 (O.valuation a) * max 1 (O.valuation b)) → σ.gam ![1, c] ≠ ⊤ :=
    fun p q g0Impl e => ne_top_of_le_ne_top (add_ne_top.2 ⟨p, q⟩) (σ.gamBound_4 g0Impl fun O _ => e O)
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap q => simpa only [map_ratCast, eq_ratCast] using (σ.algebraMapInProof_34 (q : AlgebraicClosureCarrier)).2.2
  | add a b _ _ p q =>
    exact k p q one_ne_zero fun O => by
      rw [map_one, one_mul]
      exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) ((O.valuation.map_add a b).trans (max_le
        (le_mul_of_le_of_one_le (le_max_right _ _) (le_max_left _ _)) (le_mul_of_one_le_of_le (le_max_left _ _) (le_max_right _ _))))
  | inv a _ p =>
    rcases eq_or_ne a 0 with rfl | a0
    · rwa [_root_.inv_zero]
    exact k p p a0 fun O => by
      rw [mul_max, mul_one, map_inv₀, mul_inv_cancel₀ ((map_ne_zero _).2 a0), max_comm]
      exact le_mul_of_le_of_one_le (le_refl _) (le_max_left _ _)
  | mul a b _ _ p q =>
    exact k p q one_ne_zero fun O => by
      rw [map_one, one_mul, O.valuation.map_mul]
      exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) (mul_le_mul' (le_max_right _ _) (le_max_right _ _))
theorem gamNeTop_4 (D : TwoFamGenSymData σ) {a : σ.Q} (ha : a ∈ D.E) : σ.gam ![1, a] ≠ ⊤ := gamNeTop_3 (by
  rintro _ ⟨p, rfl⟩
  exact ne_top_of_le_ne_top (D.one.trans_ne one_ne_top) (σ.gamBound_3
    (fun e => one_ne_zero (congrFun e 0)) (Fin.forall_fin_two.2 ⟨⟨(p.1, 0), (D.mem p.1).2.symm⟩, p, rfl⟩))) ha
theorem valuationLeMul_2 {Ω ι : Type} [Field Ω] [Fintype ι] (O : ValuationSubring Ω) {G : MvPolynomial ι Ω} {t : ℕ} (h : G.IsHomogeneous t)
    (z : ι → Ω) (w : Ω) {d} (hd : ∀ α ∈ G.support, O.valuation (G.coeff α * w) ≤ d) :
    O.valuation (aeval z G * w) ≤ valueGroupInProof O z ^ t * d := by
  rw [show aeval z G = eval z G from rfl, eval_eq', Finset.sum_mul]
  refine O.valuation.map_sum_le fun α a => ?_
  rw [mul_right_comm, mul_comm, map_mul, map_prod]
  refine mul_le_mul' ?_ (hd α a)
  have e : ∑ j, α j = t := (Finsupp.degree_eq_sum α).symm.trans (by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n))
  rw [← e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun j _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (UltrafilterTendstoAtTopRepData.valuationBound_26 O z j) _)
theorem valueGroupBound_3 {Ω τ : Type} [Field Ω] [Fintype τ] {M δ t : ℕ} {I : Ideal (subringInProof_4 M Ω)} {F : Fin (M + 1) → subringInProof_4 M Ω}
    {G : Fin (M + 1) → Fin (M + 1) → subringInProof_4 M Ω} (hG : ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ I ∧ ∀ j, (G i j).IsHomogeneous t)
    (c : τ → Ω) (hc : ∀ i j, ∀ α ∈ (G i j).support, ∃ u, (G i j).coeff α = c u) {z : Fin (M + 1) → Ω} (z0 : z ≠ 0) (zeroMembership_2 : I ≤ colLeSpan Ω z)
    (O : ValuationSubring Ω) : valueGroupInProof O z ^ δ ≤ valueGroupInProof O fun p : τ × Fin (M + 1) => c p.1 * eNNRealIdentity F z p.2 := by
  obtain ⟨k, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (z i)
  obtain ⟨l, analyticAtInProof⟩ := Function.ne_iff.1 z0
  have v0 : 0 < valueGroupInProof O z := (zero_lt_iff.2 ((map_ne_zero _).2 analyticAtInProof)).trans_le (UltrafilterTendstoAtTopRepData.valuationBound_26 O z l)
  have e1 : z k ^ (t + δ) = ∑ j, aeval z (G k j) * eNNRealIdentity F z j := by
    have : aeval z _ = 0 := zeroMembership_2 (hG k).1
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, eNNRealIdentity] using this
  refine le_of_mul_le_mul_left ?_ (pow_pos v0 t)
  rw [← pow_add, show valueGroupInProof O z ^ (t + δ) = O.valuation (z k ^ (t + δ)) from (congrArg (· ^ _) e).trans (map_pow _ _ _).symm, e1]
  exact O.valuation.map_sum_le fun j _ => valuationLeMul_2 O ((hG k).2 j) z _ fun α a => let ⟨u, hu⟩ := hc k j α a
    hu ▸ UltrafilterTendstoAtTopRepData.valuationBound_26 O (fun p : τ × Fin (M + 1) => c p.1 * eNNRealIdentity F z p.2) (u, j)
theorem gamBound_8 (D : submoduleInProof_22 σ) {t : ℕ} {G : Fin (D.M + 1) → Fin (D.M + 1) → subringInProof_4 D.M σ.Q}
    (hG : ∀ i, X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t) {τ : Type} [Fintype τ] {c : τ → σ.Q}
    (c0 : c ≠ 0) (hc : ∀ i j, ∀ α ∈ (G i j).support, ∃ u, (G i j).coeff α = c u) {x} (hx : x ∈ D.P) : σ.gam x ≤ σ.gam c := by
  obtain ⟨z, z0, zeroMembership_2, hz⟩ := repDistinct D hx (fun _ => affineHeightImpl) fun _ _ z => affineHeightIdentity z
  obtain ⟨C, hC⟩ := σ.affineHeightBound_5 z (fun p : τ × Fin (D.M + 1) => c p.1 * eNNRealIdentity D.F z p.2) z0 D.δ 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one]
    exact valueGroupBound_3 hG c hc z0 zeroMembership_2 O
  have := σ.eNNRealBound_3 (f := fun i => affineHeightImpl fun j => σ.rep (x j) i) (g := fun i => affineHeightImpl fun j => σ.rep (c j) i) (C := C)
    zero_le_one zero_le_one (by
      filter_upwards [hC, hz, eventually_all.2 fun p : τ × Fin (D.M + 1) => σ.repIdentity (c p.1) (eNNRealIdentity D.F z p.2), σ.algebraMapNeZero_4 c0,
        σ.algebraMapNeZero_4 (mt (D.nd z zeroMembership_2) z0)] with i h1 h2 h3 h4 h5
      rw [funext h3, affineHeightIdentity_3 h4 h5, Nat.cast_one] at h1
      linarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ D.δ by exact_mod_cast D.two) (affineHeightNonneg fun j => σ.rep (z j) i),
        h2.1, h2.2])
  rwa [ofReal_one, one_mul, one_mul] at this

theorem hb : AffineHeightSubfieldCondition := fun σ D => by
  obtain ⟨t, G, h⟩ := (subgroupInProof_5 σ D.tosubmoduleInProof_22).2.2 D.E D.differentiableOnGtEval
  exact ⟨_, σ.gamNeTop (fun u : Σ p : Fin (D.M + 1) × Fin (D.M + 1), (G p.1 p.2).support =>
    (G u.1.1 u.1.2).coeff u.2) fun u => gamNeTop_4 D (((h _).2 _).2 _), fun x => gamBound_8 D.tosubmoduleInProof_22 (fun i => ⟨(h i).1, fun j => ((h i).2 j).1⟩)
      (fun e => one_ne_zero (congrFun e none)) fun i j α a => ⟨some ⟨(i, j), α, a⟩, rfl⟩⟩

end
end UniformBoundedness.MatrixMvPolynomialCondition_3
