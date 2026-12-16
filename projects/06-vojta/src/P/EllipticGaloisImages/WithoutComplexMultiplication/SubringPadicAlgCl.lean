module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.ArithmeticAction

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Filter Topology Polynomial
open scoped MatrixGroups Classical

namespace LargeGaloisImage.A
noncomputable section
variable {O : ValuationSubring ℂ} {N : ℕ} [Fact (1 < N)]

theorem matrixInProof_63 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans Fact.out).ne'
theorem zMemO_3 {z : ℂ} (h : z ∈ GenElimCondition.subringInProof_6 N) : z ∈ O := by
  refine (Subring.closure_le (t := O.toSubring)).2 ?_ h
  rintro _ rfl
  refine zMemO (n := N) (zero_lt_one.trans Fact.out).ne' ?_
  rw [← AddChar.map_nsmul_eq_pow]
  simp
theorem matrixMulMemMem (h : (6 * N : ℂ)⁻¹ ∈ O) : (2 : ℂ)⁻¹ ∈ O ∧ (3 : ℂ)⁻¹ ∈ O ∧ (N : ℂ)⁻¹ ∈ O := by
  have := matrixInProof_63 (N := N)
  refine ⟨?_, ?_, ?_⟩
  · convert mul_mem (natCast_mem O (3 * N)) h using 1; push_cast; field_simp; norm_num
  · convert mul_mem (natCast_mem O (2 * N)) h using 1; push_cast; field_simp; norm_num
  · convert mul_mem (natCast_mem O 6) h using 1; push_cast; field_simp
theorem matrixPowerSeries_2 (h : (6 * N : ℂ)⁻¹ ∈ O) {a : Fin 2 → ZMod N} (ha : a ≠ 0) : Hom O N 1 (·.x N a) := by
  have := matrixInProof_63 (N := N)
  have : (π : ℂ) ≠ 0 := by simp
  refine ⟨_, frameMemSubring_2 ((GenElimCondition.powerSeries_5 N a ha).algebraMapInProof_6 ((2 * π) ^ 2)⁻¹) fun n => ?_, funext fun P => ?_⟩
  · convert neg_mem (mul_mem (mul_mem (matrixMulMemMem h).1 h) (zMemO_3 (GenElimCondition.powerSeriesMemSubring N a ha n))) using 1
    simp only [PowerSeries.coeff_C_mul]; field_simp; ring
  · simp only [frameInProof.x, Pi.mul_apply, pow_one, valuationInProof_2]; field_simp

theorem existsSubmoduleAnalyticAt {β : Type} (Φ : SL(2, ℤ) → β) (h : ∀ g g', zMod_92 (N := N) g = zMod_92 g' → Φ g = Φ g')
    (T : SL(2, ℤ) → β → β) (e : ∀ g k, T k (Φ g) = Φ (g * k)) :
    ∃ s : Finset β, (∀ x, x ∈ s ↔ ∃ g, Φ g = x) ∧ ∀ k, Set.BijOn (T k) s s := by
  have f : (Set.range Φ).Finite := (Set.finite_range (Φ ∘ Function.invFun (zMod_92 (N := N)))).subset (by
    rintro _ ⟨g, rfl⟩; exact ⟨zMod_92 g, h _ _ (Function.invFun_eq ⟨g, rfl⟩)⟩)
  refine ⟨f.toFinset, fun x => f.mem_toFinset, fun k => ?_⟩
  rw [f.coe_toFinset]
  refine (f.surjOn_iff_bijOn_of_mapsTo (by rintro _ ⟨g, rfl⟩; exact ⟨_, (e g k).symm⟩)).1 ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g * k⁻¹, rfl⟩, by rw [e, inv_mul_cancel_right]⟩
theorem coeffIdentity_16 {ι : Type} (s : Finset ι) (F : ι → frameInProof → ℂ) (P : frameInProof) (n : ℕ) :
    (∏ i ∈ s, (X + C (F i))).coeff n P = (∏ i ∈ s, (X + C (F i P))).coeff n := by
  have := coeff_map (p := ∏ i ∈ s, (X + C (F i))) (Pi.evalRingHom (fun _ => ℂ) P) n
  simpa [Polynomial.map_prod] using this.symm
theorem arithmeticActionSubring_2 (Φ : SL(2, ℤ) → frameInProof → ℂ) (h : ∀ g g', zMod_92 (N := N) g = zMod_92 g' → Φ g = Φ g')
    (e : ∀ g k P, Φ g (arithmeticActionImpl k P) = Φ (g * k) P) (m : ∀ g, Φ g ∈ subringInProof_51 O N) {P : frameInProof} (c : P.c₄ ∈ O) : Φ 1 P ∈ O := by
  obtain ⟨s, s1, s2⟩ := existsSubmoduleAnalyticAt Φ h (fun k F => F ∘ arithmeticActionImpl k) fun g k => funext (e g k)
  refine neg_mem_iff.1 (zMemO_4 (q := ∏ F ∈ s, (X + C (F P))) (monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _)
    (fun n => ?_) (by rw [eval_prod]; exact Finset.prod_eq_zero ((s1 _).2 ⟨1, rfl⟩) (by simp)))
  obtain ⟨H, hH⟩ := aevalIdentity_418 (Hom.powerSeriesEqTeichmuller (O := O) (N := N) (k := 0) (by
    simpa using Hom.coeff (k := 0) (s := s) (F := fun F => F) (fun F hF => ⟨F, by
      obtain ⟨g, rfl⟩ := (s1 F).1 hF; exact m g, by simp⟩) n)) fun k P => by
    rw [coeffIdentity_16, coeffIdentity_16]
    exact congrArg (coeff · n) (Finset.prod_nbij _ (s2 k).1 (s2 k).2.1 (s2 k).2.2 fun _ _ => rfl)
  rw [← coeffIdentity_16 s fun F => F, hH, powIdentity_7, show P.c₄ ^ 3 = algebraMap O ℂ (⟨_, c⟩ ^ 3) from rfl, aeval_algebraMap_apply]
  exact Subtype.prop _
theorem mvPolynomialInr (h : (6 * N : ℂ)⁻¹ ∈ O) {P : frameInProof} (c : P.c₄ ∈ O) {a : Fin 2 → ZMod N} (ha : a ≠ 0) : P.x N a ∈ O := by
  have := arithmeticActionSubring_2 (N := N) (fun g P => P.x N (zMod_92 g a) ^ 6) (fun g g' e => by rw [e])
    (fun g k P => by rw [arithmeticActionEqZMod, zModIdentity_76]) (fun g => Hom.powerSeriesEqTeichmuller (k := 1) ((matrixPowerSeries_2 h (zModNeZero_16 g ha)).pow 6)) c
  rw [zModEqA] at this
  exact zMemO (by norm_num) this
theorem subNotMemNonunits (h : (6 * N : ℂ)⁻¹ ∈ O) {P : frameInProof} (c : P.c₄ ∈ O) {a b : Fin 2 → ZMod N} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a ≠ b) (h2 : a ≠ -b) : P.x N a - P.x N b ∉ O.nonunits := by
  have W := GenElimCondition.habHprod univFilterModularForm cardCondition_2.1 N
  have := arithmeticActionSubring_2 (N := N) (fun g P => (P.x N (zMod_92 g a) - P.x N (zMod_92 g b))⁻¹ ^ 12) (fun g g' e => by rw [e])
    (fun g k P => by rw [arithmeticActionEqZMod, arithmeticActionEqZMod, zModIdentity_76, zModIdentity_76]) (fun g => by
      obtain ⟨-, m, A, β, β', b1Impl, -, b2Impl⟩ := W _ _ (zModNeZero_16 g ha) (zModNeZero_16 g hb) ((injectiveZMod_5 g).ne h1)
        fun e => h2 (injectiveZMod_5 g (e.trans (mulVec_neg _ _).symm))
      convert mul_mem (frameMemSubring (pow_mem (matrixMulMemMem h).2.2 m)) (frameMemSubring_3 b2Impl fun n => zMemO_3 (b1Impl n).2) using 1
      funext P
      have := matrixInProof_63 (N := N)
      simp only [Pi.mul_apply, periodPair_9, frameInProof.x, ← P.metricStrictBound, ← sub_div, inv_div, div_pow, inv_pow, div_div_eq_mul_div]
      rw [← mul_div_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ this), ← pow_mul]) c
  simp only [zModEqA] at this
  rw [O.mem_nonunits_iff_or, not_or, not_not]
  exact ⟨by rw [frameInProof.x, frameInProof.x, ← sub_div]; exact div_ne_zero (sub_ne_zero.2 ((W a b ha hb h1 h2).1 _)) (valueNeZero_26 P),
    zMemO (by norm_num) this⟩

theorem totalDegreeEqAeval_2 : SubmoduleLiftCondition := fun O N P hN h c a ha => by
  have : Fact (1 < N) := ⟨hN⟩
  exact ⟨mvPolynomialInr h c ha, fun b hb k => not_not.1 fun n => subNotMemNonunits h c ha hb (not_or.1 n).1 (not_or.1 n).2 k⟩

def TwoFamGenSymData (P : frameInProof) : Prop := P.c₄ ≠ 0 ∧ P.c₆ ≠ 0
variable (O) in
def subringPadicAlgCl (θ : frameInProof → ℂ) : Subring (frameInProof → ℂ) := Subring.closure {F | (∃ c ∈ O, F = fun _ => c) ∨ F = frameInProof.c₄ ∨ F = frameInProof.c₆ ∨ F = θ}
variable {θ : frameInProof → ℂ}
theorem subringSubsetClosureMem_2 {c : ℂ} (h : c ∈ O) : (fun _ => c) ∈ subringPadicAlgCl O θ := Subring.subset_closure (.inl ⟨c, h, rfl⟩)
theorem frameMembership_2 : frameInProof.c₄ ∈ subringPadicAlgCl O θ := Subring.subset_closure (.inr (.inl rfl))
theorem frameMembership_3 : frameInProof.c₆ ∈ subringPadicAlgCl O θ := Subring.subset_closure (.inr (.inr (.inl rfl)))
theorem subringSubsetClosureMem_3 : θ ∈ subringPadicAlgCl O θ := Subring.subset_closure (.inr (.inr (.inr rfl)))
theorem toSubringBound : subringPadicAlgCl O 0 ≤ subringPadicAlgCl O θ := Subring.closure_le.2 (by
  rintro _ (⟨c, h, rfl⟩ | rfl | rfl | rfl); exacts [subringSubsetClosureMem_2 h, frameMembership_2, frameMembership_3, zero_mem _])
theorem existsAevalIdentity_5 {k : ℕ} {F : frameInProof → ℂ} (h : Hom O N k F) (inv : ∀ g P, F (arithmeticActionImpl g P) = F P) :
    ∃ R ∈ subringPadicAlgCl O 0, ∀ P, TwoFamGenSymData P → F P = R P := by
  obtain ⟨a, a', b, b', n, e1, e2, e⟩ : ∃ a a' b b' n, a + a' = 2 ∧ b + b' = 1 ∧ k + 2 * (a + 1) + 3 * (b + 1) = 6 * n :=
    ⟨(k + 2) % 3, 2 - (k + 2) % 3, (k + 1) % 2, 1 - (k + 1) % 2,
      (k + 2 * ((k + 2) % 3 + 1) + 3 * ((k + 1) % 2 + 1)) / 6, by omega, by omega, by omega⟩
  obtain ⟨H, hH⟩ := aevalIdentity_418 (Hom.powerSeriesEqTeichmuller (e ▸ (h.mul (frameInProof_65.pow (a + 1))).mul (frameInProof_62.pow (b + 1))))
    fun g P => by simp only [Pi.mul_apply, Pi.pow_apply, inv, arithmeticActionIdentity_97, arithmeticActionIdentity_111]
  simp only [Pi.mul_apply, Pi.pow_apply] at hH
  have rtImpl : ∀ (H : O[X]) (r : O), aeval (r : ℂ) H = 0 → X - C r ∣ H := fun H r e => dvd_iff_isRoot.2
    (Subtype.ext ((aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) r H).symm.trans e))
  have pt : ∀ z, ∃ P : frameInProof, modularFormDiscriminant P.τ = z := fun z =>
    let ⟨τ, h⟩ := cardCondition_2.1.1 z; let ⟨P, e⟩ := existsFrame_2 τ; ⟨P, e ▸ h⟩
  obtain ⟨H, rfl⟩ := rtImpl H 0 (by
    obtain ⟨P, e⟩ := pt 0
    have := hH P
    rw [e, pow_eq_zero_iff (n := 3) (by norm_num) |>.1 ((powIdentity_7 P).symm.trans e)] at this
    simpa using this.symm)
  obtain ⟨H, rfl⟩ := rtImpl H 1728 (by
    obtain ⟨P, e⟩ := pt 1728
    have := hH P
    rw [e, pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((subEqPow P).symm.trans (sub_eq_zero.2 e))] at this
    change aeval (1728 : ℂ) H = 0
    simpa using this.symm)
  refine ⟨frameInProof.c₄ ^ a' * frameInProof.c₆ ^ b' * ∑ i ∈ Finset.range (H.natDegree + 1), (fun _ => (H.coeff i : ℂ)) * (frameInProof.c₄ ^ 3) ^ i,
    mul_mem (mul_mem (pow_mem frameMembership_2 _) (pow_mem frameMembership_3 _))
      (sum_mem fun i _ => mul_mem (subringSubsetClosureMem_2 (H.coeff i).2) (pow_mem (pow_mem frameMembership_2 _) _)), fun P g => ?_⟩
  have := hH P
  simp only [map_mul, map_sub, aeval_X, map_zero, sub_zero, map_ofNat] at this
  rw [subEqPow, powIdentity_7, aeval_eq_sum_range] at this
  refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (a + 1) g.1) (pow_ne_zero (b + 1) g.2)) ?_
  rw [← mul_assoc, this]
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply]
  rw [show P.c₆ ^ 2 = P.c₆ ^ b' * P.c₆ ^ (b + 1) by rw [← pow_add]; congr 1; omega]
  nth_rw 1 [show P.c₄ ^ 3 = P.c₄ ^ a' * P.c₄ ^ (a + 1) by rw [← pow_add]; congr 1; omega]
  simp only [Algebra.smul_def, ValuationSubring.algebraMap_apply]
  ring

theorem finitePresentationInProof {β : Type} [DecidableEq β] {s : Finset β} {T : SL(2, ℤ) → β → β} (hT : ∀ k, Set.BijOn (T k) s s) (t : β → frameInProof → ℂ)
    (t1 : ∀ x ∈ s, Hom O N 1 (t x)) (t2 : ∀ k x P, t x (arithmeticActionImpl k P) = t (T k x) P) {x₀ : β} (h0 : x₀ ∈ s) :
    (∃ (n : ℕ) (R : ℕ → frameInProof → ℂ), (∀ i, R i ∈ subringPadicAlgCl O 0) ∧ ∀ P, TwoFamGenSymData P → ∀ z,
      ∏ x ∈ s, (z + t x P) = ∑ i ∈ Finset.range n, R i P * z ^ i) ∧
    ∀ r : β → frameInProof → ℂ, (∀ x ∈ s, r x ∈ subringInProof_51 O N) → (∀ k x P, r x (arithmeticActionImpl k P) = r (T k x) P) →
      ∃ S ∈ subringPadicAlgCl O (t x₀), ∀ P, TwoFamGenSymData P → S P = r x₀ P * ∏ x ∈ s.erase x₀, (-t x₀ P + t x P) := by
  have key : ∀ q : (frameInProof → ℂ)[X], (∀ i, ∃ R ∈ subringPadicAlgCl O 0, ∀ P, TwoFamGenSymData P → q.coeff i P = R P) →
      ∃ (n : ℕ) (R : ℕ → frameInProof → ℂ), (∀ i, R i ∈ subringPadicAlgCl O 0) ∧ ∀ P, TwoFamGenSymData P → ∀ z,
        (q.map (Pi.evalRingHom (fun _ => ℂ) P)).eval z = ∑ i ∈ Finset.range n, R i P * z ^ i := fun q h => by
    choose R a b using h
    exact ⟨_, R, a, fun P g z => by
      rw [eval_map, eval₂_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by rw [← b i P g]; rfl⟩
  constructor
  · simpa [Polynomial.map_prod, eval_prod] using key _ fun i => existsAevalIdentity_5 (Hom.coeff t1 i) fun k P => by
      rw [coeffIdentity_16, coeffIdentity_16]
      exact congrArg (coeff · i) (Finset.prod_nbij _ (hT k).1 (hT k).2.1 (hT k).2.2 fun _ _ => by rw [t2])
  intro r r1 r2
  obtain ⟨n, R, a, b⟩ := key (∑ x ∈ s, C (r x) * ∏ y ∈ s.erase x, (X + C (t y))) fun i => by
    simp only [finsetSum_coeff, coeff_C_mul]
    refine existsAevalIdentity_5 (k := 0 + 1 * (s.card - 1 - i)) (Hom.mprInProof fun x hx => Hom.mul ⟨_, r1 x hx, by simp⟩
      (Finset.card_erase_of_mem hx ▸ Hom.coeff (fun y hy => t1 y (Finset.mem_of_mem_erase hy)) i)) fun k P => ?_
    simp only [Finset.sum_apply, Pi.mul_apply, coeffIdentity_16, r2, t2]
    refine Finset.sum_nbij _ (hT k).1 (hT k).2.1 (hT k).2.2 fun x hx => ?_
    rw [← Finset.prod_image (f := fun y => X + C (t y P)) ((hT k).2.1.mono (Finset.erase_subset x s))]
    congr 4
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_erase, Finset.coe_erase,
      (hT k).2.1.image_sdiff_subset (Set.singleton_subset_iff.2 hx), (hT k).image_eq, Set.image_singleton]
  refine ⟨∑ i ∈ Finset.range n, R i * (-t x₀) ^ i, sum_mem fun i _ => mul_mem (toSubringBound (a i))
    (pow_mem (neg_mem subringSubsetClosureMem_3) _), fun P g => ?_⟩
  have := b P g (-t x₀ P)
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_add, map_X, map_C,
    eval_finsetSum, eval_mul, eval_prod, eval_add, eval_X, eval_C, Pi.evalRingHom_apply] at this
  rw [Finset.sum_eq_single_of_mem x₀ h0 fun x _ ne => mul_eq_zero_of_right _
    (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ne.symm, h0⟩) (neg_add_cancel _))] at this
  simpa using this.symm
end
end LargeGaloisImage.A
