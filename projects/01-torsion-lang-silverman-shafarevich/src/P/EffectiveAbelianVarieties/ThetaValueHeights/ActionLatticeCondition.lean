import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization Matrix SubgroupRingAutMatrixActionData

namespace UnivFilterCondition

section quotientAddGroup_2

variable {g : ℕ}

noncomputable def toFunMapAdd_23 (Ω : Matrix (Fin g) (Fin g) ℂ) : V (Fin g) →ₗ[ℝ] (Fin g → ℂ) where
  toFun := mapsToIdentity Ω
  map_add' a b := by
    ext i
    simp only [mapsToIdentity, ofRealIdentity, mulVec, dotProduct, Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.ofReal_add, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    ext i
    simp only [mapsToIdentity, ofRealIdentity, mulVec, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul, Pi.add_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem quotientAddGroupEq (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) : toFunMapAdd_23 Ω a = mapsToIdentity Ω a := rfl

theorem injectiveInProof_233 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) : Function.Injective (toFunMapAdd_23 Ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h1 : a.1 = 0 := by
    have hm : (Ω.map Complex.im) *ᵥ a.1 = 0 := by
      ext i
      have := congrArg Complex.im (congrFun ha i)
      simpa [quotientAddGroupEq, mapsToIdentity, ofRealIdentity, mulVec, dotProduct, Complex.im_sum, Complex.mul_im] using this
    by_contra hNeInProof
    have := h.2.dotProduct_mulVec_pos hNeInProof
    rw [hm, dotProduct_zero] at this
    exact lt_irrefl _ this
  have h2 : a.2 = 0 := by
    ext i
    have := congrFun ha i
    simp only [quotientAddGroupEq, mapsToIdentity, ofRealIdentity, h1, Pi.add_apply, Pi.zero_apply] at this
    simpa [mulVec, dotProduct, ofRealIdentity] using this
  exact Prod.ext h1 h2

theorem finrankIdentity_3 : Module.finrank ℝ (V (Fin g)) = Module.finrank ℝ (Fin g → ℂ) := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  ring

noncomputable def linearEquivOfBijective_3 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) : V (Fin g) ≃ₗ[ℝ] (Fin g → ℂ) :=
  LinearEquiv.ofBijective (toFunMapAdd_23 Ω) ⟨injectiveInProof_233 h,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrankIdentity_3).1 (injectiveInProof_233 h)⟩

noncomputable def toFunInvFun {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) : V (Fin g) →ₗ[ℝ] V (Fin g) :=
  (linearEquivOfBijective_3 h).symm.toLinearMap ∘ₗ (Complex.I • LinearMap.id) ∘ₗ (linearEquivOfBijective_3 h).toLinearMap

theorem applySymmApplyEq {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (v : V (Fin g)) :
    mapsToIdentity Ω (toFunInvFun h v) = Complex.I • mapsToIdentity Ω v := by
  have := (linearEquivOfBijective_3 h).apply_symm_apply (Complex.I • mapsToIdentity Ω v)
  exact this

theorem wIdentity_40 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) {v w : V (Fin g)} (hw : mapsToIdentity Ω w = Complex.I • mapsToIdentity Ω v) :
    w = toFunInvFun h v :=
  injectiveInProof_233 h (by rw [quotientAddGroupEq, quotientAddGroupEq, hw, applySymmApplyEq])

theorem topIdentity_38 : Submodule.span ℝ (Set.range (existsEncArr : ZmultiplesCarrier (Fin g) → V (Fin g))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hx : x = ∑ i, x.1 i • existsEncArr ((Pi.single i 1, 0) : ZmultiplesCarrier (Fin g)) +
      ∑ i, x.2 i • existsEncArr ((0, Pi.single i 1) : ZmultiplesCarrier (Fin g)) := by
    ext j <;> simp only [existsEncArr, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      simp [Pi.single_apply] <;>
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)] <;> simp
  rw [hx]
  exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

end quotientAddGroup_2

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {Y : SubgroupRingAutMatrixActionData g' k' Γ}

theorem realIdentity_13 (ψ : Hom Y X) (w : V (Fin g')) : ψ.real (toFunInvFun Y.pNeEval w) = toFunInvFun X.pNeEval (ψ.real w) := by
  obtain ⟨N, hN⟩ := ψ.linear
  refine wIdentity_40 X.pNeEval ?_
  rw [hN, applySymmApplyEq, hN, mulVec_smul]

def submoduleInProof_155 (φ : Hom Y X) : Submodule ℚ (ZmultiplesCarrier (Fin g)) := ⨆ ρ : Hom X X, LinearMap.range (ρ.comp φ).mvPolynomialDistinct

theorem realMemSubmodule (φ : Hom Y X) (ρ : Hom X X) (w : V (Fin g')) :
    ρ.real (φ.real w) ∈ Submodule.span ℝ (existsEncArr '' (submoduleInProof_155 φ : Set (ZmultiplesCarrier (Fin g)))) := by
  have key : Submodule.span ℝ (Set.range (existsEncArr : ZmultiplesCarrier (Fin g') → V (Fin g'))) ≤
      (Submodule.span ℝ (existsEncArr '' (submoduleInProof_155 φ : Set (ZmultiplesCarrier (Fin g))))).comap (ρ.real ∘ₗ φ.real) := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    refine Submodule.subset_span ⟨(ρ.comp φ).mvPolynomialDistinct c, Submodule.mem_iSup_of_mem ρ ⟨c, rfl⟩, ?_⟩
    show existsEncArr (ρ.mvPolynomialDistinct (φ.mvPolynomialDistinct c)) = ρ.real (φ.real (existsEncArr c))
    rw [φ.hRealIdentity, ρ.hRealIdentity]
  exact key (topIdentity_38 ▸ Submodule.mem_top)

theorem addIdentity_32 (a b : ZmultiplesCarrier (Fin g)) : existsEncArr (a + b) = existsEncArr a + existsEncArr b := map_add toFunMapAdd a b

theorem valueEqZero_101 : existsEncArr (0 : ZmultiplesCarrier (Fin g)) = 0 := map_zero toFunMapAdd

theorem submoduleInProof_519 (φ : Hom Y X) : SubmoduleSpanCondition_31 X.Ω (submoduleInProof_155 φ) := by
  intro v hvImpl w hw
  rw [wIdentity_40 X.pNeEval hw]
  have key : Submodule.span ℝ (existsEncArr '' (submoduleInProof_155 φ : Set (ZmultiplesCarrier (Fin g)))) ≤
      (Submodule.span ℝ (existsEncArr '' (submoduleInProof_155 φ : Set (ZmultiplesCarrier (Fin g))))).comap (toFunInvFun X.pNeEval) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    refine Submodule.iSup_induction _ (motive := fun u : ZmultiplesCarrier (Fin g) =>
      toFunInvFun X.pNeEval (existsEncArr u) ∈ Submodule.span ℝ (existsEncArr '' (submoduleInProof_155 φ : Set (ZmultiplesCarrier (Fin g))))) hu ?_ ?_ ?_
    · rintro ρ _ ⟨c, rfl⟩
      show toFunInvFun X.pNeEval (existsEncArr (ρ.mvPolynomialDistinct (φ.mvPolynomialDistinct c))) ∈ _
      rw [← ρ.hRealIdentity, ← φ.hRealIdentity, ← realIdentity_13 ρ, ← realIdentity_13 φ]
      exact realMemSubmodule φ ρ _
    · rw [valueEqZero_101, map_zero]
      exact zero_mem _
    · intro x y hx hy
      rw [addIdentity_32, map_add]
      exact add_mem hx hy
  exact key hvImpl

theorem wIdentityMapZero : SubmoduleSpanCondition_31 X.Ω ⊥ := by
  intro v hvImpl w hw
  have hv0Impl : v = 0 := by
    simpa [valueEqZero_101] using hvImpl
  rw [wIdentity_40 X.pNeEval hw, hv0Impl, map_zero]
  exact zero_mem _

theorem addSubgroupNotMem (cut : SubmoduleEvenCondition) (X : SubgroupRingAutMatrixActionData g k Γ) (a : V (Fin g)) (ν : ℕ) (g₀ : g ≠ 0)
    (measureInProof_22 : ν ≠ 0) (hs : EvenLatticeCondition X (.range fun ρ : Hom X X => ρ.real a)) : ν • a ∉ X.addSubgroupInProof_3 := by
  intro ha
  have ne : (⊥ : Submodule ℚ (ZmultiplesCarrier (Fin g))) ≠ ⊤ := by
    intro h
    have h1 : ((Pi.single ⟨0, Nat.pos_of_ne_zero g₀⟩ 1, 0) : ZmultiplesCarrier (Fin g)) ∈ (⊥ : Submodule ℚ (ZmultiplesCarrier (Fin g))) :=
      h ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1
    have h2 := congrArg (fun x : ZmultiplesCarrier (Fin g) => x.1 ⟨0, Nat.pos_of_ne_zero g₀⟩) h1
    simp at h2
  obtain ⟨r, r₀, erImpl, F, F₀, hF, hz⟩ := cut g k Γ X ⊥ ν ne measureInProof_22 wIdentityMapZero
  refine F₀ (hs r r₀ erImpl F hF ?_)
  rintro _ ⟨ρ, rfl⟩
  refine hz _ 0 (zero_mem _) ?_
  rw [sub_zero, ← map_nsmul]
  exact ρ.realMemAddSubgroup ha

theorem submoduleEqTop_40 (cut : SubmoduleEvenCondition) (X : SubgroupRingAutMatrixActionData g k Γ) (a : V (Fin g)) (ν : ℕ) (measureInProof_22 : ν ≠ 0)
    (hs : EvenLatticeCondition X (.range fun ρ : Hom X X => ρ.real a)) (φ : Hom Y X) (b : V (Fin g'))
    (hb : ν • a - φ.real b ∈ X.addSubgroupInProof_3) : submoduleInProof_155 φ = ⊤ := by
  by_contra ne
  obtain ⟨r, r₀, erImpl, F, F₀, hF, hz⟩ := cut g k Γ X (submoduleInProof_155 φ) ν ne measureInProof_22 (submoduleInProof_519 φ)
  refine F₀ (hs r r₀ erImpl F hF ?_)
  rintro _ ⟨ρ, rfl⟩
  refine hz _ _ (realMemSubmodule φ ρ b) ?_
  rw [← map_nsmul, ← map_sub]
  exact ρ.realMemAddSubgroup hb

def ActionLatticeCondition (X : SubgroupRingAutMatrixActionData g k Γ) (σ : Γ) (p : ℕ) (x : ZmultiplesCarrier (Fin g)) : Prop :=
  ∃ s : ℕ, p ^ s • (X.action σ (x : ZmultiplesCarrier (Fin g) ⧸ X.lattice) - (x : ZmultiplesCarrier (Fin g) ⧸ X.lattice)) = 0

theorem latticePowAdd {σ : Γ} {p : ℕ} {x y : ZmultiplesCarrier (Fin g)} (hx : ActionLatticeCondition X σ p x) (hy : ActionLatticeCondition X σ p y) :
    ActionLatticeCondition X σ p (x + y) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  refine ⟨s + t, ?_⟩
  have e₁ : ∀ z : ZmultiplesCarrier (Fin g) ⧸ X.lattice, p ^ (s + t) • z = p ^ s • p ^ t • z := fun z => by rw [pow_add, mul_smul]
  have e₂ : ∀ z : ZmultiplesCarrier (Fin g) ⧸ X.lattice, p ^ (s + t) • z = p ^ t • p ^ s • z := fun z => by
    rw [pow_add, mul_comm, mul_smul]
  rw [QuotientAddGroup.mk_add, map_add, add_sub_add_comm, smul_add, e₂, hs, e₁, ht, smul_zero, smul_zero, add_zero]

theorem latticeMulSmul {σ : Γ} {p : ℕ} (hp : p.Prime) (hY : Y.ActionCondition_3 σ p) (ψ : Hom Y X) (c : ZmultiplesCarrier (Fin g')) :
    ActionLatticeCondition X σ p (ψ.mvPolynomialDistinct c) := by
  obtain ⟨m₁, hQuotientAddGroup, hm₁⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap c
  have hm : (k' * m₁) • c ∈ Y.lattice := by
    rw [mul_smul]
    exact Y.exponent _ hm₁
  obtain ⟨s, m', hm', hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero Y.ne_zero hQuotientAddGroup) p hp.one_lt.ne'
  have isRelPrimeBind : Nat.Coprime (p ^ s) m' := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hm')
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 isRelPrimeBind
  have realInProof_34 : ((k' * m₁ : ℕ) : ℤ) • c ∈ Y.lattice := by rw [natCast_zsmul]; exact hm
  have hc : c = (u * (p ^ s : ℕ) : ℤ) • c + (v * m' : ℤ) • c := by rw [← add_smul, huv, one_smul]
  have h1 : ((m' • ((u * (p ^ s : ℕ) : ℤ) • c) : ZmultiplesCarrier (Fin g')) : ZmultiplesCarrier (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, ← natCast_zsmul, smul_smul]
    have : ((m' : ℤ) * (u * (p ^ s : ℕ))) = u * ((k' * m₁ : ℕ) : ℤ) := by rw [hmeq]; push_cast; ring
    rw [this, ← smul_smul]
    exact Y.lattice.zsmul_mem realInProof_34 u
  have xEqY_8 := ψ.action σ _ _ (hY m' _ hm' (by rw [← QuotientAddGroup.mk_nsmul]; exact h1))
  have h2 : (((p ^ s) • ((v * m' : ℤ) • c) : ZmultiplesCarrier (Fin g')) : ZmultiplesCarrier (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, ← natCast_zsmul, smul_smul]
    have : (((p ^ s : ℕ) : ℤ) * (v * m')) = v * ((k' * m₁ : ℕ) : ℤ) := by rw [hmeq]; push_cast; ring
    rw [this, ← smul_smul]
    exact Y.lattice.zsmul_mem realInProof_34 v
  obtain ⟨c', hc'⟩ := QuotientAddGroup.mk_surjective (Y.action σ ((v * m' : ℤ) • c : ZmultiplesCarrier (Fin g')))
  have expIdentity_138 := ψ.action σ _ _ hc'.symm
  have h3 : ((p ^ s • (c' - (v * m' : ℤ) • c) : ZmultiplesCarrier (Fin g')) : ZmultiplesCarrier (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, smul_sub, hc', ← map_nsmul,
      ← QuotientAddGroup.mk_nsmul, h2, map_zero, zero_sub, neg_eq_zero]
  refine ⟨s, ?_⟩
  have h4 := (QuotientAddGroup.eq_zero_iff _).2 (ψ.lattice _ ((QuotientAddGroup.eq_zero_iff _).1 h3))
  rw [map_nsmul, map_sub, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub] at h4
  conv_lhs => rw [hc, map_add, QuotientAddGroup.mk_add, map_add, xEqY_8, expIdentity_138]
  rw [add_sub_add_left_eq_sub]
  exact h4

theorem quotientAddGroupMkSurjective_2 {φ : Hom Y X} (htop : submoduleInProof_155 φ = ⊤) {σ : Γ} {p : ℕ} (hp : p.Prime)
    (hY : Y.ActionCondition_3 σ p) : X.ActionCondition_3 σ p := by
  intro n y hn hy
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hx : x ∈ submoduleInProof_155 φ := htop ▸ Submodule.mem_top
  obtain ⟨s, hs⟩ : ActionLatticeCondition X σ p x := by
    refine Submodule.iSup_induction _ (motive := ActionLatticeCondition X σ p) hx ?_ ?_ ?_
    · rintro ρ _ ⟨c, rfl⟩
      exact latticeMulSmul hp hY (ρ.comp φ) c
    · exact ⟨0, by simp⟩
    · intro x y hx hy
      exact latticePowAdd hx hy
  have hn' : n • (X.action σ (x : ZmultiplesCarrier (Fin g) ⧸ X.lattice) - (x : ZmultiplesCarrier (Fin g) ⧸ X.lattice)) = 0 := by
    rw [smul_sub, ← map_nsmul, hy, map_zero, sub_zero]
  have isRelPrimeBind : Nat.Coprime (p ^ s) n := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hn)
  have h1 : addOrderOf (X.action σ (x : ZmultiplesCarrier (Fin g) ⧸ X.lattice) - (x : ZmultiplesCarrier (Fin g) ⧸ X.lattice)) ∣ 1 :=
    isRelPrimeBind.gcd_eq_one ▸ Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hs) (addOrderOf_dvd_of_nsmul_eq_zero hn')
  have h2 := addOrderOf_dvd_iff_nsmul_eq_zero.1 h1
  rw [one_smul] at h2
  exact sub_eq_zero.1 h2

end UnivFilterCondition

theorem cardBound : SubmoduleEvenCondition → UnivFilterCondition := by
  intro cut g k Γ X a ν g₀ measureInProof_22 hs
  refine ⟨UnivFilterCondition.addSubgroupNotMem cut X a ν g₀ measureInProof_22 hs, fun g' k' Y φ b hb S hY => ?_⟩
  intro e p _ ι σ γ hp hσ hγ
  exact UnivFilterCondition.quotientAddGroupMkSurjective_2 (UnivFilterCondition.submoduleEqTop_40 cut X a ν measureInProof_22 hs φ b hb) Fact.out (hY e p ι σ γ hp hσ hγ)

end ExplicitAbelianVarieties.ThetaHeights
