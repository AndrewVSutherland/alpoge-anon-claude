module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.WithoutComplexMultiplication
public import P.EllipticGaloisImages.LatticeIsogenies.WeierstrassCurvePeriodPairEq
public import P.EllipticGaloisImages.LatticeIsogenies.ExistsToAlgebraFaithfulSMul
public import P.EllipticGaloisImages.LatticeIsogenies.AlgebraMapEqP
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass
public import P.SerreUniformityBounds.WeilRepresentationForms.XMemAlgebraMap

@[expose] public section

open Corollaries UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace LargeGaloisImage.C

theorem exists_liftImpl {K : Type} [Field K] (ι : K →+* ℂ) :
    ∃ f : AlgebraicClosure K →+* ℂ, f.comp (algebraMap K _) = ι := by
  let := ι.toAlgebra
  exact ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).toRingHom,
    RingHom.ext (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).commutes⟩

theorem ext : Ext := fun K _ _ ι => ⟨existsToAlgebraFaithfulSMul ι, fun z h => by
  obtain ⟨f, rfl⟩ := exists_liftImpl ι
  obtain ⟨y, rfl⟩ := CorollariesCondition_18.SpaceAnalyticAtCondition.xMemAlgebraMap f z {z} (Set.finite_singleton z)
    fun σ s => h σ fun x => s _
  obtain ⟨x, rfl⟩ := xMemAlgebraMap_3 (x := y) fun g => by
    obtain ⟨σ, s⟩ := CorollariesCondition_18.SpaceAnalyticAtCondition.existsRangeRestrictFieldEquivField f g
    exact f.injective ((s y).symm.trans (h σ fun x => by simp [s]))
  exact ⟨x, rfl⟩⟩

theorem weierstrassPIdentity_20 {L : PeriodPair} {z w : ℂ} (h : z - w ∈ L.lattice) : L.weierstrassP z = L.weierstrassP w := by
  simpa using L.weierstrassP_add_coe w ⟨_, h⟩

theorem weierstrassPIdentity_25 (σ : ℂ →+* ℂ) {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : CorollariesCondition_2 W L)
    (hM : CorollariesCondition_2 (W.map σ) M) {t u : ℂ}
    (h : toAffinePoint_3 (W.map σ) M u = toAffinePoint_16 σ (toAffinePoint_3 W L t)) :
    (t ∈ L.lattice ↔ u ∈ M.lattice) ∧ (t ∉ L.lattice → M.weierstrassP u = σ (L.weierstrassP t)) := by
  have hF := derivWeierstrassPDerivWeierstrass
  have k : t ∈ L.lattice ↔ u ∈ M.lattice := by
    rw [← latticeIff_2 hF hL, ← latticeIff_2 hF hM, h]
    exact (map_eq_zero_iff (toAffinePoint_11 σ rfl) (injectiveInProof_15 σ rfl)).symm
  refine ⟨k, fun ht => ?_⟩
  obtain ⟨h₁, e₁⟩ := existsToAffineNonsingular_2 hF hL ht
  obtain ⟨h₂, e₂⟩ := existsToAffineNonsingular_2 hF hM (k.not.1 ht)
  rw [e₁, e₂] at h
  simp only [toAffinePoint_16] at h
  injection h with hx
  simp only [weierstrassPInProof, map_sub, map_div₀, WeierstrassCurve.map_b₂, map_ofNat] at hx
  linear_combination hx

theorem weierstrassPIdentity (σ : ℂ →+* ℂ) {L₁ L₂ M₁ M₂ : PeriodPair} (a₂ : M₁.g₂ = σ L₁.g₂) (a₃ : M₁.g₃ = σ L₁.g₃)
    (b₂ : M₂.g₂ = σ L₂.g₂) (b₃ : M₂.g₃ = σ L₂.g₃) {β : ℂ} (hValuePos_27 : β ≠ 0)
    (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) : (∀ ω ∈ M₁.lattice, σ β * ω ∈ M₂.lattice) ∧
    ∀ z ∉ L₁.lattice, ∀ u ∉ M₁.lattice, M₁.weierstrassP u = σ (L₁.weierstrassP z) →
      (β * z ∈ L₂.lattice ↔ σ β * u ∈ M₂.lattice) ∧
      (β * z ∉ L₂.lattice → M₂.weierstrassP (σ β * u) = σ (L₂.weierstrassP (β * z))) := by
  have hF := derivWeierstrassPDerivWeierstrass
  let W : WeierstrassCurve ℂ := ⟨0, 0, 0, -L₁.g₂ / 4, -L₁.g₃ / 4⟩
  have hL : CorollariesCondition_2 W L₁ := by
    constructor <;> simp [W, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆] <;> ring
  have hM : CorollariesCondition_2 (W.map σ) M₁ :=
    ⟨by rw [a₂, hL.1, W.map_c₄, map_div₀, map_ofNat], by rw [a₃, hL.2, W.map_c₆, map_div₀, map_ofNat]⟩
  obtain ⟨L', hL', c₂, c₃, -⟩ := latticeEqWeierstrassP L₂ hValuePos_27
  obtain ⟨s, hs⟩ := existsLatticeCondition (L := L₁) (L' := L') fun ω hω => (hL' ω).2 (hβ ω hω)
  obtain ⟨M', s', hs', e, he⟩ := lEqWeierstrassP hF σ hL hM hs
  have hValueNonneg_29 := (map_ne_zero σ).2 hValuePos_27
  obtain ⟨M₃, hComputable, d₂, d₃, -⟩ := latticeEqWeierstrassP M₂ hValueNonneg_29
  have hM' : ∀ z, z ∈ M'.lattice ↔ σ β * z ∈ M₂.lattice := fun z => by
    rw [← hComputable, latticeIdentity (L := M') (L' := M₃)]
    · rw [d₂, b₂, ← map_pow, ← map_mul, ← c₂, weierstrassPIdentity_2 hs', weierstrassPIdentity_2 hs,
        ← Finset.sum_coe_sort s', ← Finset.sum_coe_sort s, ← e.sum_comp]
      simp only [fun t => (he t).1, map_add, map_sum, map_sub, map_mul, map_pow, map_ofNat, a₂]
    · rw [d₃, b₃, ← map_pow, ← map_mul, ← c₃, weierstrassPIdentity_3 hs', weierstrassPIdentity_3 hs,
        ← Finset.sum_coe_sort s', ← Finset.sum_coe_sort s, ← e.sum_comp]
      simp only [fun t => (he t).1, map_add, map_sum, map_sub, map_mul, map_pow, map_ofNat, a₂, a₃]
  have m : ∀ ω ∈ M₁.lattice, σ β * ω ∈ M₂.lattice := fun ω h => (hM' ω).1 (hs'.1 h)
  refine ⟨m, fun z hz u hu h => ?_⟩
  obtain ⟨z', hz'⟩ := surjectiveInProof_3 hF hM (toAffinePoint_16 σ (toAffinePoint_3 W L₁ z))
  have P0 := weierstrassPIdentity_25 σ hL hM hz'
  have Pt := fun t : s => weierstrassPIdentity_25 σ hL hM (t := z - t) (u := z' - e t) (by
    refine (map_sub (toAffinePoint_13 hF hM) _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (map_sub (toAffinePoint_13 hF hL) _ _)).symm
    refine Eq.trans ?_ (map_sub (toAffinePoint_27 σ) _ _).symm
    exact congrArg₂ _ hz' (he t).2)
  have ker : β * z ∈ L₂.lattice ↔ σ β * z' ∈ M₂.lattice := by
    rw [← hL', ← hM']
    constructor
    · intro k
      obtain ⟨t, ht, k⟩ := (hs.2.2.2 z k).resolve_left hz
      simpa using add_mem (hs'.1 ((Pt ⟨t, ht⟩).1.1 k)) (hs'.2.1 _ (e ⟨t, ht⟩).2).1
    · intro k
      obtain ⟨t', ht, k⟩ := (hs'.2.2.2 z' k).resolve_left (P0.1.not.1 hz)
      obtain ⟨t, r⟩ := e.surjective ⟨t', ht⟩
      simpa using add_mem (hs.1 ((Pt t).1.2 (by rwa [r]))) (hs.2.1 _ t.2).1
  have val : β * z ∉ L₂.lattice → M₂.weierstrassP (σ β * z') = σ (L₂.weierstrassP (β * z)) := fun k => by
    have Q := fun t : s => (Pt t).2 fun h => k ((hL' z).1 (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1))
    rw [(weierstrassPIdentity_4 hValueNonneg_29 hM' hs' z').1, (weierstrassPIdentity_4 hValuePos_27 hL' hs z).1,
      ← Finset.sum_coe_sort s', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, P0.2 hz, Q, fun t => (he t).1]
  rcases (hF M₁).2 u hu z' (P0.1.not.1 hz) (h.trans (P0.2 hz).symm) with k | k <;> have k := m _ k
  · rw [mul_sub] at k
    exact ⟨ker.trans ⟨fun a => by simpa using add_mem k a, fun a => by simpa using sub_mem a k⟩,
      fun a => (weierstrassPIdentity_20 k).trans (val a)⟩
  · rw [mul_add] at k
    exact ⟨ker.trans ⟨fun a => by simpa using sub_mem k a, fun a => by simpa using sub_mem k a⟩,
      fun a => (weierstrassPIdentity_20 (w := -(σ β * z')) (by simpa using k)).trans ((M₂.weierstrassP_neg _).trans (val a))⟩

def mvPolynomialEqAeval (τ : ℍ) (w : Fin 2 → ℤ) : ℂ := w 0 - w 1 * τ
def matrixSymplecticGroup (β : ℂ) (X : subringInProof_33) (τ τ' : ℍ) : Prop := ∀ w, β * mvPolynomialEqAeval τ w = mvPolynomialEqAeval τ' (X *ᵥ w)

variable {τ τ' : ℍ} {X : subringInProof_33} {β : ℂ}

theorem ringHomIffBind {z : ℂ} : z ∈ (periodPair_3 τ).lattice ↔ ∃ w, mvPolynomialEqAeval τ w = z :=
  PeriodPair.mem_lattice.trans ⟨fun ⟨m, n, e⟩ => ⟨![m, -n], by simpa [mvPolynomialEqAeval, periodPair_3] using e⟩,
    fun ⟨w, e⟩ => ⟨w 0, -w 1, by simpa [mvPolynomialEqAeval, periodPair_3, sub_eq_add_neg] using e⟩⟩

theorem wIdentity_15 {w w' : Fin 2 → ℤ} (h : mvPolynomialEqAeval τ w = mvPolynomialEqAeval τ w') : w = w' := by
  have a : w 1 = w' 1 := by simpa [mvPolynomialEqAeval, τ.im_ne_zero] using congrArg Complex.im h
  have b : w 0 = w' 0 := by simpa [mvPolynomialEqAeval, a] using h
  exact funext (Fin.forall_fin_two.2 ⟨b, a⟩)

theorem matrixSymplecticGroup.zModIff (h : matrixSymplecticGroup β X τ τ') : ∀ ω ∈ (periodPair_3 τ).lattice, β * ω ∈ (periodPair_3 τ').lattice := fun ω k => by
  obtain ⟨w, rfl⟩ := ringHomIffBind.1 k
  exact ringHomIffBind.2 ⟨_, (h w).symm⟩

theorem existsWIdentityDetFinTwo (h : NullCondition X τ τ') : ∃ β ≠ 0, matrixSymplecticGroup β X τ τ' := by
  refine ⟨mvPolynomialEqAeval τ' ![X 0 0, X 1 0], fun z => ?_, fun w => ?_⟩
  · have := wIdentity_15 (w' := 0) (z.trans (by simp [mvPolynomialEqAeval]))
    have a : X 0 0 = 0 := congrFun this 0
    have b : X 1 0 = 0 := congrFun this 1
    simpa [det_fin_two, a, b] using h.1
  · simp [mvPolynomialEqAeval, mulVec, dotProduct]
    linear_combination (-w 1 : ℂ) * h.2

theorem existsNullCondition_7 (hValuePos_27 : β ≠ 0) (h : ∀ ω ∈ (periodPair_3 τ).lattice, β * ω ∈ (periodPair_3 τ').lattice) :
    ∃ X, NullCondition X τ τ' ∧ matrixSymplecticGroup β X τ τ' := by
  obtain ⟨a, singleIdentity⟩ := ringHomIffBind.1 (h _ (ringHomIffBind.2 ⟨![1, 0], rfl⟩))
  obtain ⟨b, evalIdentity⟩ := ringHomIffBind.1 (h _ (ringHomIffBind.2 ⟨![0, 1], rfl⟩))
  simp [mvPolynomialEqAeval] at singleIdentity evalIdentity
  refine ⟨!![a 0, b 0; a 1, b 1], ⟨?_, ?_⟩, fun w => ?_⟩
  · have a1 := congrArg Complex.re singleIdentity
    have a2 := congrArg Complex.im singleIdentity
    have b1Impl := congrArg Complex.re evalIdentity
    have b2Impl := congrArg Complex.im evalIdentity
    simp at a1 a2 b1Impl b2Impl
    have k : ((a 0 : ℝ) * b 1 - b 0 * a 1) * τ'.im = Complex.normSq β * τ.im := by
      rw [Complex.normSq_apply]
      linear_combination (b 1 * τ'.im) * a1 - β.re * b2Impl - (a 1 * τ'.im) * b1Impl + (β.re * τ.re - β.im * τ.im) * -a2
    have := (mul_pos_iff_of_pos_right τ'.im_pos).1 (k ▸ mul_pos (Complex.normSq_pos.2 hValuePos_27) τ.im_pos)
    simpa [det_fin_two] using (by exact_mod_cast this : (0 : ℤ) < a 0 * b 1 - b 0 * a 1)
  · simp
    linear_combination (τ : ℂ) * singleIdentity + evalIdentity
  · simp [mvPolynomialEqAeval, mulVec, dotProduct]
    linear_combination (-w 0 : ℂ) * singleIdentity - w 1 * evalIdentity

variable {N : ℕ} [NeZero N]

theorem presheafMemLocalRing {w : Fin 2 → ℤ} : mvPolynomialEqAeval τ w / N ∈ (periodPair_3 τ).lattice ↔ ∀ i, (w i : ZMod N) = 0 := by
  have : (N : ℂ) ≠ 0 := NeZero.ne _
  simp only [ringHomIffBind, eq_div_iff this, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun ⟨v, e⟩ i => ⟨v i, ?_⟩, fun h => ?_⟩
  · rw [← wIdentity_15 (τ := τ) (w := (N : ℤ) • v) (w' := w) (by rw [← e]; simp [mvPolynomialEqAeval]; ring)]; simp
  · choose v hvImpl using h
    exact ⟨v, by simp [mvPolynomialEqAeval, hvImpl]; ring⟩

omit [NeZero N] in
theorem finCasesEq_6 (a : Fin 2 → ZMod N) : elimCexp N a τ = mvPolynomialEqAeval τ (fun i => (a i).val) / N := by
  simp only [elimCexp, mvPolynomialEqAeval, Int.cast_natCast]

theorem submoduleMembership_30 {a : Fin 2 → ZMod N} : elimCexp N a τ ∈ (periodPair_3 τ).lattice ↔ a = 0 := by
  simp [finCasesEq_6, presheafMemLocalRing, funext_iff]

theorem matrixSymplecticGroup.evalEqSuccAbove (h : matrixSymplecticGroup β X τ τ') (a : Fin 2 → ZMod N) :
    (β * elimCexp N a τ ∈ (periodPair_3 τ').lattice ↔ polynomialIdentity N X *ᵥ a = 0) ∧
      (periodPair_3 τ').weierstrassP (β * elimCexp N a τ) = periodPairWeierstrassP N (polynomialIdentity N X *ᵥ a) τ' := by
  have k : β * elimCexp N a τ - elimCexp N (polynomialIdentity N X *ᵥ a) τ' ∈ (periodPair_3 τ').lattice := by
    have s : ∀ v w, mvPolynomialEqAeval τ' v - mvPolynomialEqAeval τ' w = mvPolynomialEqAeval τ' (v - w) := fun v w => by simp [mvPolynomialEqAeval]; ring
    rw [finCasesEq_6, finCasesEq_6, ← mul_div_assoc, h, ← sub_div, s, presheafMemLocalRing]
    simp [mulVec, dotProduct]
  exact ⟨Iff.trans ⟨fun a => by simpa using sub_mem a k, fun a => by simpa using add_mem k a⟩ submoduleMembership_30, weierstrassPIdentity_20 k⟩

end LargeGaloisImage.C
