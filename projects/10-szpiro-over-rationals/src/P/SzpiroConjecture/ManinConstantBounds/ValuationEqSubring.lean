module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition

@[expose] public section

namespace Corollaries

namespace WeierstrassCurvePeriodPairCondition_8

open Filter Topology

noncomputable def valuationEqSubring (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

lemma meromorphicInProof_2 : Meromorphic (valuationEqSubring W L) := by
  unfold valuationEqSubring
  fun_prop

lemma analyticAtInProof_61 {z : ℂ} (hz : z ∉ L.lattice) : AnalyticAt ℂ (valuationEqSubring W L) z := by
  have h₁ := L.analyticOnNhd_derivWeierstrassP z hz
  have h₂ := L.analyticOnNhd_weierstrassP z hz
  unfold valuationEqSubring
  fun_prop

lemma meromorphicOrderAtIdentity : meromorphicOrderAt (valuationEqSubring W L) 0 = -3 := by
  have hP : meromorphicOrderAt L.weierstrassP 0 = -2 := L.order_weierstrassP 0 (zero_mem _)
  have hP' : meromorphicOrderAt L.derivWeierstrassP 0 = ((-3 : ℤ) : WithTop ℤ) := by
    rw [← L.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv (by norm_num) (by rw [hP]; norm_num)
  have hA : (-2 : WithTop ℤ) ≤ meromorphicOrderAt ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP) 0 := by
    classical
    rw [meromorphicOrderAt_smul (by fun_prop) (by fun_prop), meromorphicOrderAt_const, hP]
    split_ifs <;> simp
  have hB : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) 0 :=
    analyticAt_const.meromorphicOrderAt_nonneg
  have hrestImpl : ((-3 : ℤ) : WithTop ℤ) < meromorphicOrderAt
      ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP + fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) 0 := by
    refine lt_of_lt_of_le ?_ (meromorphicOrderAt_add (by fun_prop) (by fun_prop))
    have h₃₂ : ((-3 : ℤ) : WithTop ℤ) < -2 := WithTop.coe_lt_coe.2 (by norm_num : (-3 : ℤ) < -2)
    have toAffineNonsingular_9 : (-2 : WithTop ℤ) ≤ 0 := WithTop.coe_le_coe.2 (by norm_num : (-2 : ℤ) ≤ 0)
    exact lt_of_lt_of_le h₃₂ (le_min hA (toAffineNonsingular_9.trans hB))
  have hsplit : valuationEqSubring W L = L.derivWeierstrassP +
      ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP + fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) := by
    ext z
    simp only [valuationEqSubring, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [hsplit, meromorphicOrderAt_add_eq_left_of_lt (by fun_prop) (hP' ▸ hrestImpl), hP']
  rfl

lemma divEqMulInvEq {z : ℂ} (hz : z ∉ L.lattice) :
    latticeDerivWeierstrassP W L z = ((-2 : ℂ) • (valuationEqSubring W L)⁻¹) z := by
  simp [latticeDerivWeierstrassP, hz, valuationEqSubring, div_eq_mul_inv]

lemma filterUpwardsSelfMemNhdsWithinNe (x : ℂ) : latticeDerivWeierstrassP W L =ᶠ[𝓝[≠] x] (-2 : ℂ) • (valuationEqSubring W L)⁻¹ := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds x)] with z hzx hz
  exact divEqMulInvEq W L fun h ↦ hz ⟨h, hzx⟩

lemma meromorphicInProof : Meromorphic (latticeDerivWeierstrassP W L) := fun x ↦
  ((meromorphicInProof_2 W L x).inv.const_smul (-2 : ℂ)).congr (filterUpwardsSelfMemNhdsWithinNe W L x).symm

lemma meromorphicOrderAtIdentity_3 (x : ℂ) :
    meromorphicOrderAt (latticeDerivWeierstrassP W L) x = -meromorphicOrderAt (valuationEqSubring W L) x := by
  rw [meromorphicOrderAt_congr (filterUpwardsSelfMemNhdsWithinNe W L x),
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num), meromorphicOrderAt_inv]

lemma addIdentity_1164 {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    latticeDerivWeierstrassP W L (z + l) = latticeDerivWeierstrassP W L z := by
  have h₁ : L.weierstrassP (z + l) = L.weierstrassP z := L.weierstrassP_add_coe z ⟨l, hl⟩
  have h₂ : L.derivWeierstrassP (z + l) = L.derivWeierstrassP z :=
    L.derivWeierstrassP_add_coe z ⟨l, hl⟩
  have h₃ : z + l ∈ L.lattice ↔ z ∈ L.lattice := Submodule.add_mem_iff_left (p := L.lattice) hl
  by_cases hz : z ∈ L.lattice
  · simp [latticeDerivWeierstrassP, hz, h₃.2 hz]
  · simp [latticeDerivWeierstrassP, hz, mt h₃.1 hz, h₁, h₂]

lemma meromorphicOrderAtNeTop (x : ℂ) : meromorphicOrderAt (valuationEqSubring W L) x ≠ ⊤ :=
  MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    ((meromorphicInProof_2 W L).meromorphicOn (s := Set.univ)) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ x)
    (by rw [meromorphicOrderAtIdentity]; exact WithTop.coe_ne_top)

lemma addEqCountable {l : ℂ} (hl : l ∉ L.lattice) :
    {z | latticeDerivWeierstrassP W L (z + l) = latticeDerivWeierstrassP W L z}.Countable := by
  have hf := meromorphicInProof W L
  have hMeromorphicAtGt : Meromorphic (latticeDerivWeierstrassP W L ∘ (· + l) - latticeDerivWeierstrassP W L) :=
    (Meromorphic.meromorphic_comp_add_const_iff_meromorphic.2 hf).sub hf
  have h₀ : meromorphicOrderAt (latticeDerivWeierstrassP W L ∘ (· + l) - latticeDerivWeierstrassP W L) 0 ≠ ⊤ := by
    intro htop
    have heq : latticeDerivWeierstrassP W L ∘ (· + l) =ᶠ[𝓝[≠] 0] latticeDerivWeierstrassP W L := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.1 htop] with z hz
      simpa [sub_eq_zero] using hz
    have h₁ := meromorphicOrderAt_congr heq
    rw [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add,
      meromorphicOrderAtIdentity_3, meromorphicOrderAtIdentity_3, meromorphicOrderAtIdentity] at h₁
    have hnn := (analyticAtInProof_61 W L hl).meromorphicOrderAt_nonneg
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (meromorphicOrderAtNeTop W L l)
    rw [← hn] at h₁ hnn
    have h₂ : -n = (3 : ℤ) := by
      apply WithTop.coe_injective
      change -(n : WithTop ℤ) = ((3 : ℤ) : WithTop ℤ)
      rw [h₁]
      norm_num
    have h₃ : (0 : ℤ) ≤ n := by exact_mod_cast hnn
    omega
  have hallImpl : ∀ u ∈ Set.univ, meromorphicOrderAt (latticeDerivWeierstrassP W L ∘ (· + l) - latticeDerivWeierstrassP W L) u ≠ ⊤ :=
    fun u _ ↦ MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (hMeromorphicAtGt.meromorphicOn (s := Set.univ)) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ u) h₀
  have hcod := MeromorphicAt.MeromorphicOn.codiscreteWithin_setOfPred_ne_zero
    (hMeromorphicAtGt.meromorphicOn (s := Set.univ)) hallImpl
  have hcountImpl := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin
      (s := {z | (latticeDerivWeierstrassP W L ∘ (· + l) - latticeDerivWeierstrassP W L) z = 0}) (U := Set.univ)
      hcod)
  simpa [sub_eq_zero] using hcountImpl

end WeierstrassCurvePeriodPairCondition_8

theorem meromorphicAddIdentity : WeierstrassCurvePeriodPairCondition_8 := fun W L ↦
  ⟨WeierstrassCurvePeriodPairCondition_8.meromorphicInProof W L, fun _ hl z ↦ WeierstrassCurvePeriodPairCondition_8.addIdentity_1164 W L hl z,
    fun _ hl ↦ WeierstrassCurvePeriodPairCondition_8.addEqCountable W L hl⟩

end Corollaries
