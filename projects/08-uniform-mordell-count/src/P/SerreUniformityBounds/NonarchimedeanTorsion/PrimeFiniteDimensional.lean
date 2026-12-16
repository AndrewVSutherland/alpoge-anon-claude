module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition3

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField Module WeierstrassCurve

private lemma valuationLtOne_115 (F : Type) [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) : ∃ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) < 1 := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨Q, isMaximalInProof_12, hQ⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  have hspanImpl : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hQb : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hspanImpl Q
  refine ⟨⟨Q, isMaximalInProof_12.isPrime, hQb⟩, ?_⟩
  have hmem : ((p : ℤ) : ℤ) ∈ Q.under ℤ := by
    rw [← hQ.over]
    exact Ideal.subset_span rfl
  rw [Ideal.under, Ideal.mem_comap] at hmem
  have hcast : (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) := (map_natCast _ p).symm
  rw [hcast, HeightOneSpectrum.valuation_lt_one_iff_mem]
  simpa using hmem

private lemma idealStrictBound {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact w.isPrime.ne_top
  exact_mod_cast (by omega : 1 < Ideal.absNorm w.asIdeal)

private lemma algebraMapLtOne_43 {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ}
    {D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} (hvImpl : IsNonarchimedeanAlgebraicClosure w v D)
    {x : F} (hx : x ≠ 0) (hw : w.valuation F x < 1) : v (algebraMap F _ x) < 1 := by
  rw [hvImpl.2.2.1 x hx]
  have h0 : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hpos : 0 < vAdd w x := by
    rw [vAdd, neg_pos, WithZero.log_lt_iff_lt_exp h0, WithZero.exp_zero]
    exact hw
  exact zpow_lt_one_of_neg₀ (idealStrictBound w) (by omega)

private lemma algebraMapLeOne_54 {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ}
    {D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} (hvImpl : IsNonarchimedeanAlgebraicClosure w v D)
    (x : F) (hw : w.valuation F x ≤ 1) : v (algebraMap F _ x) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [hvImpl.2.2.1 x hx]
  have h0 : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hnn : 0 ≤ vAdd w x := by
    rw [vAdd, neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]
    exact hw
  exact zpow_le_one_of_nonpos₀ (idealStrictBound w).le (by omega)

private lemma oneLeProd {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  revert h
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a s ha ih h
  rw [Finset.prod_insert ha]
  have h1 := h a (Finset.mem_insert_self a s)
  have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
  nlinarith

private lemma oneBound_262 {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i)
    (hprodImpl : ∏ i ∈ s, f i = 1) {k : ℕ} (hk : k ∈ s) : f k ≤ 1 := by
  have hrestImpl : 1 ≤ ∏ i ∈ s.erase k, f i :=
    oneLeProd fun i hi => h i (Finset.mem_of_mem_erase hi)
  have hsplit := Finset.mul_prod_erase s f hk
  rw [hprodImpl] at hsplit
  nlinarith [h k hk]

theorem primeFiniteDimensional : CorollariesCondition_283 := by
  classical
  intro isWeightedHomogeneous_33 hcovInProof_2 iSupConstZero oneZsmul hconstInProof_3 hTypeInProof_22 hx'UInProof F _ _ W p K hΔ hp hPBound_4 hK hj hAlgebraMapIdentity_27
  have : Fact p.Prime := ⟨hp⟩
  have : FiniteDimensional F K := hK
  by_contra hle
  have hlt : 12 * finrank F K * finrank ℚ F < p := by omega
  obtain ⟨w, hw⟩ := valuationLtOne_115 F hp
  obtain ⟨v, D, rationalInProof_3⟩ := hTypeInProof_22 F w
  have submoduleZMod_125 : IsNonarchimedean v := rationalInProof_3.1
  have hp0 : (p : F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hvp : v (p : AlgebraicClosure F) < 1 := by
    simpa using algebraMapLtOne_43 rationalInProof_3 hp0 hw
  have hValueNeZero_15 : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using hΔ
  have hc4Impl : v (W.baseChange (AlgebraicClosure F)).c₄ ^ 3 ≤
      v (W.baseChange (AlgebraicClosure F)).Δ := by
    have hOneBound_32 := algebraMapLeOne_54 rationalInProof_3 (jInv W) (hj w hw)
    have hpos : 0 < v (W.baseChange (AlgebraicClosure F)).Δ := v.pos hValueNeZero_15
    simp only [jInv, map_div₀, map_pow] at hOneBound_32
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
      at hpos ⊢
    rwa [div_le_one hpos] at hOneBound_32
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (W.baseChange (AlgebraicClosure F)).Δ
    (by norm_num : 0 < 12)
  have hPBound : 5 ≤ p := by omega
  have honeImpl : ∀ T : AlgebraMapCarrier W, addOrderOf T = p →
      1 ≤ v (icoTwoCubic (W.baseChange (AlgebraicClosure F)) p T) := by
    intro T hT
    rw [isWeightedHomogeneous_33 _ v _ δ p T submoduleZMod_125 hValueNeZero_15 hp hPBound hvp hc4Impl hδ hT]
    exact oneLeProd fun k _ => one_le_pow₀ (le_max_left _ _)
  obtain ⟨e, he, hprodImpl⟩ := hx'UInProof F W p hΔ (by omega)
  obtain ⟨T₀, hT₀, hρ⟩ := hcovInProof_2 F W p K w v D e hΔ hPBound hK hw rationalInProof_3 he hprodImpl hAlgebraMapIdentity_27 honeImpl hlt
  have hint : ∀ k ∈ Finset.Ico 1 p,
      v (xRepInProof (W.baseChange (AlgebraicClosure F)) δ (k • T₀)) ≤ 1 := by
    have algebraMapInProof_148 := le_antisymm hρ (honeImpl T₀ hT₀)
    rw [isWeightedHomogeneous_33 _ v _ δ p T₀ submoduleZMod_125 hValueNeZero_15 hp hPBound hvp hc4Impl hδ hT₀] at algebraMapInProof_148
    intro k hk
    have hk1Impl := oneBound_262 (fun i _ => one_le_pow₀ (le_max_left _ _)) algebraMapInProof_148 hk
    have hmax : max 1 (v (xRepInProof (W.baseChange (AlgebraicClosure F)) δ (k • T₀))) ≤ 1 :=
      (pow_le_one_iff_of_nonneg (zero_le_one.trans (le_max_left _ _)) (by norm_num)).mp hk1Impl
    exact (le_max_right _ _).trans hmax
  have hkeyImpl : ∀ n : ℤ, n • T₀ = 0 → (p : ℤ) ∣ n := fun n hn => by
    rw [← hT₀]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hn
  have hT0Impl : T₀ ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hT₀
    exact hp.one_lt.ne hT₀
  have hAlgebraMapNeMapNeZero_2 : (1 : ℤ) • T₀ ≠ 0 := by rwa [one_zsmul]
  have hcyc := hconstInProof_3 F W p K w v D T₀ hΔ hp hPBound_4 hK hw rationalInProof_3 hAlgebraMapIdentity_27 hT₀ (by
    intro σ hσ
    have hpT : p • T₀ = 0 := by rw [← hT₀]; exact addOrderOf_nsmul_eq_zero T₀
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp (hAlgebraMapIdentity_27 σ hσ.1 T₀ hpT)
    refine ⟨c, hc.symm, ?_⟩
    have hClosedBallMembership : v (xRepInProof (W.baseChange (AlgebraicClosure F)) δ T₀) ≤ 1 := by
      simpa using hint 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have hcong := oneZsmul F W v δ p σ T₀ c submoduleZMod_125 hΔ hp hPBound hvp hδ hσ.2 hc.symm hClosedBallMembership
    have hinj : Function.Injective (pointsAlgebraicClosure W σ) := by
      unfold pointsAlgebraicClosure
      exact WeierstrassCurve.Affine.Point.map_injective _
    have hc6Impl : (c ^ 6) • T₀ ≠ 0 := by
      intro h0
      have hpc : (p : ℤ) ∣ c := Int.Prime.dvd_pow' hp (hkeyImpl _ h0)
      have hcTImpl : c • T₀ = 0 := by
        rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hT₀]
        exact hpc
      apply hT0Impl
      apply hinj
      rw [← hc, hcTImpl, map_zero]
    have hsep := iSupConstZero _ v _ δ p T₀ submoduleZMod_125 hValueNeZero_15 hp hPBound hvp hc4Impl hδ hT₀ hint (c ^ 6) 1 hc6Impl hAlgebraMapNeMapNeZero_2
      (by rwa [one_zsmul])
    rw [one_zsmul] at hsep
    rcases hsep with h | h
    · have hz : (c ^ 6 - 1) • T₀ = 0 := by rw [sub_zsmul, h, one_zsmul]; abel
      have hd : ((c ^ 6 - 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hkeyImpl _ hz)
      push_cast at hd
      have h6Impl : (c : ZMod p) ^ 6 = 1 := sub_eq_zero.mp hd
      calc (c : ZMod p) ^ 12 = ((c : ZMod p) ^ 6) ^ 2 := by ring
        _ = 1 := by rw [h6Impl, one_pow]
    · have hz : (c ^ 6 + 1) • T₀ = 0 := by rw [add_zsmul, h, one_zsmul]; abel
      have hd : ((c ^ 6 + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hkeyImpl _ hz)
      push_cast at hd
      have h6Impl : (c : ZMod p) ^ 6 = -1 := eq_neg_of_add_eq_zero_left hd
      calc (c : ZMod p) ^ 12 = ((c : ZMod p) ^ 6) ^ 2 := by ring
        _ = 1 := by rw [h6Impl]; ring)
  have hpos : 0 < finrank F K * finrank ℚ F :=
    Nat.mul_pos Module.finrank_pos Module.finrank_pos
  rw [Nat.mul_assoc] at hcyc hlt
  generalize finrank F K * finrank ℚ F = n at hcyc hlt hpos
  omega

end Corollaries
