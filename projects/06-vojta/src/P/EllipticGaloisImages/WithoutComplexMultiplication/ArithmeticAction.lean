module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.WithoutComplexMultiplication
public import P.EllipticGaloisImages.LargeImageFrames.PosHACardCondition
public import P.EllipticGaloisImages.TorsionQExpansions.OutPrimeHabHprod2

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Filter Topology Polynomial
open scoped MatrixGroups Classical

namespace LargeGaloisImage.A
noncomputable section
variable {O : ValuationSubring ℂ} {N : ℕ}

theorem zMemO_4 {q : ℂ[X]} (m : q.Monic) (h : ∀ i, q.coeff i ∈ O) {z : ℂ} (e : q.eval z = 0) : z ∈ O := by
  obtain ⟨r, r1, -, addBound⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap O ℂ) q).2 fun i => ⟨⟨_, h i⟩, rfl⟩) m
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨r, addBound, by rwa [← eval_map, r1]⟩ : IsIntegral O z)
  exact y.2
theorem zMemO {z : ℂ} {n : ℕ} (hn : n ≠ 0) (h : z ^ n ∈ O) : z ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff hn] at h

theorem valueNeZero_26 (P : frameInProof) : P.u ≠ 0 := fun h => periodPairNeZero P.τ (by rw [← P.metricStrictBound, h]; simp)
theorem powIdentity_7 (P : frameInProof) : modularFormDiscriminant P.τ = P.c₄ ^ 3 := by
  rw [← cardCondition_2.2.2.2.1, periodPair_7, ← P.metricStrictBound, frameInProof.c₄]; ring
theorem subEqPow (P : frameInProof) : modularFormDiscriminant P.τ - 1728 = P.c₆ ^ 2 := by
  have h := P.metricStrictBound
  have := valueNeZero_26 P
  rw [periodPair_5] at h
  rw [powIdentity_7, frameInProof.c₄, frameInProof.c₆]
  field_simp
  linear_combination (-1728) * h
theorem existsFrame_2 (τ : ℍ) : ∃ P : frameInProof, P.τ = τ :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (periodPair_5 τ) (by norm_num : 0 < 6); ⟨⟨τ, u, h⟩, rfl⟩
def arithmeticActionImpl (g : SL(2, ℤ)) (P : frameInProof) : frameInProof := ⟨g • P.τ, GenElimCondition.corollariesInProof_15 g P.τ ^ 2 * P.u, by
  rw [(GenElimCondition.periodPairIdentity_2 g P.τ).2.2, ← P.metricStrictBound]; ring⟩
theorem valueNeZero_229 (g : SL(2, ℤ)) (P : frameInProof) : GenElimCondition.corollariesInProof_15 g P.τ ≠ 0 := fun h => valueNeZero_26 (arithmeticActionImpl g P) (by simp [arithmeticActionImpl, h])
theorem arithmeticActionIdentity_97 (g : SL(2, ℤ)) (P : frameInProof) : (arithmeticActionImpl g P).c₄ = P.c₄ := by
  have := valueNeZero_229 g P
  simp only [arithmeticActionImpl, frameInProof.c₄, (GenElimCondition.periodPairIdentity_2 g P.τ).1]; field_simp
theorem arithmeticActionIdentity_111 (g : SL(2, ℤ)) (P : frameInProof) : (arithmeticActionImpl g P).c₆ = P.c₆ := by
  have := valueNeZero_229 g P
  simp only [arithmeticActionImpl, frameInProof.c₆, (GenElimCondition.periodPairIdentity_2 g P.τ).2.1]; field_simp
def zMod_92 (g : SL(2, ℤ)) (a : Fin 2 → ZMod N) : Fin 2 → ZMod N := polynomialIdentity N (g⁻¹).1 *ᵥ a
theorem polynomialIdentityIdentity (X Y : subringInProof_33) : polynomialIdentity N (X * Y) = polynomialIdentity N X * polynomialIdentity N Y := Matrix.map_mul (f := Int.castRingHom (ZMod N))
theorem zModEqA (a : Fin 2 → ZMod N) : zMod_92 1 a = a := by simp [zMod_92, polynomialIdentity]
theorem zModIdentity_76 (g h : SL(2, ℤ)) (a : Fin 2 → ZMod N) : zMod_92 (g * h) a = zMod_92 h (zMod_92 g a) := by
  rw [zMod_92, _root_.mul_inv_rev]
  exact (congrArg (· *ᵥ a) (polynomialIdentityIdentity (h⁻¹).1 (g⁻¹).1)).trans (mulVec_mulVec ..).symm
theorem injectiveZMod_5 (g : SL(2, ℤ)) : Function.Injective (zMod_92 (N := N) g) := fun a b e => by
  simpa only [← zModIdentity_76, mul_inv_cancel, zModEqA] using congrArg (zMod_92 g⁻¹) e
theorem zModNeZero_16 (g : SL(2, ℤ)) {a : Fin 2 → ZMod N} (h : a ≠ 0) : zMod_92 g a ≠ 0 :=
  fun e => h (injectiveZMod_5 g (e.trans (mulVec_zero _).symm))
theorem arithmeticActionEqZMod [Fact (1 < N)] (g : SL(2, ℤ)) (P : frameInProof) (a : Fin 2 → ZMod N) : (arithmeticActionImpl g P).x N a = P.x N (zMod_92 g a) := by
  have := valueNeZero_229 g P
  have e := GenElimCondition.zModEqPow N g (zMod_92 g a) P.τ
  rw [show g.1.map ((↑) : ℤ → ZMod N) *ᵥ zMod_92 g a = zMod_92 g⁻¹ (zMod_92 g a) by rw [zMod_92.eq_1 g⁻¹, inv_inv], ← zModIdentity_76,
    mul_inv_cancel, zModEqA] at e
  simp only [arithmeticActionImpl, frameInProof.x, e]; field_simp

variable (O N) in
def subringInProof_51 [Fact (1 < N)] : Subring (frameInProof → ℂ) where
  carrier := {F | ∃ (f : ℍ → ℂ) (A : ℕ) (φ : PowerSeries O), HasSumPowerSeriesCondition N A f (φ.map O.subtype) ∧ ∀ P, F P = f P.τ}
  mul_mem' := fun ⟨f, A, φ, a, b⟩ ⟨g, B, ψ, c, d⟩ => ⟨fun τ => f τ * g τ, A + B, φ * ψ, by
    rw [map_mul]; exact a.mul (zero_lt_one.trans Fact.out) c, fun P => by rw [Pi.mul_apply, b, d]⟩
  add_mem' := fun ⟨f, A, φ, a, b⟩ ⟨g, B, ψ, c, d⟩ => ⟨fun τ => f τ + g τ, A + B, .X ^ B * φ + .X ^ A * ψ, by
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X]
    exact (a.powerSeries_6 B).add (add_comm B A ▸ c.powerSeries_6 A), fun P => by rw [Pi.add_apply, b, d]⟩
  neg_mem' := fun ⟨f, A, φ, a, b⟩ => ⟨fun τ => -1 * f τ, A, -φ, by simpa using a.algebraMapInProof_6 (-1), fun P => by simp [b]⟩
  zero_mem' := ⟨0, 0, 0, fun τ => by simp, fun _ => rfl⟩
  one_mem' := ⟨1, 0, 1, fun τ => by
    simpa [PowerSeries.coeff_one] using hasSum_single (f := fun n : ℕ =>
      if n = 0 then Function.Periodic.qParam N τ ^ n else 0) 0 fun n h => if_neg h, fun _ => rfl⟩
variable [Fact (1 < N)]
theorem frameMemSubring_2 {f : ℍ → ℂ} {A : ℕ} {φ : PowerSeries ℂ} (h : HasSumPowerSeriesCondition N A f φ) (c : ∀ n, φ.coeff n ∈ O) :
    (fun P : frameInProof => f P.τ) ∈ subringInProof_51 O N :=
  ⟨f, A, .mk fun n => ⟨_, c n⟩, by convert h; ext n; simp, fun _ => rfl⟩
theorem frameMemSubring_3 {f : ℍ → ℂ} {A : ℕ} {β : ℕ → ℂ} (h : SummableExpCondition N A f β) (c : ∀ n, β n ∈ O) :
    (fun P : frameInProof => f P.τ) ∈ subringInProof_51 O N := frameMemSubring_2 (φ := .mk β) (fun τ => by simpa using h.2 τ) (by simpa using c)
theorem frameMemSubring {c : ℂ} (h : c ∈ O) : (fun _ : frameInProof => c) ∈ subringInProof_51 O N := by
  obtain ⟨f, A, φ, a, b⟩ := (subringInProof_51 O N).one_mem
  exact ⟨fun τ => c * f τ, A, .C ⟨c, h⟩ * φ, by simpa using a.algebraMapInProof_6 c, fun P => by simp [← b]⟩
theorem aevalIdentity_418 {F : frameInProof → ℂ} (h : F ∈ subringInProof_51 O N) (inv : ∀ g P, F (arithmeticActionImpl g P) = F P) :
    ∃ H : O[X], ∀ P, F P = aeval (modularFormDiscriminant P.τ) H := by
  obtain ⟨f, A, φ, a, b⟩ := h
  obtain ⟨H, -, -, e⟩ := modularFormInProof_3 O ⊤ N A (fun n => φ.coeff n) f (zero_lt_one.trans Fact.out)
    (fun g τ => by obtain ⟨P, rfl⟩ := existsFrame_2 τ; rw [← b, ← inv g, b]; rfl) (fun _ => trivial) fun τ => by simpa using a τ
  exact ⟨H, fun P => (b P).trans (e _)⟩
def valuationInProof_2 (P : frameInProof) : ℂ := (2 * π) ^ 2 / P.u
variable (O N) in
def Hom (k : ℕ) (F : frameInProof → ℂ) : Prop := ∃ φ ∈ subringInProof_51 O N, F = φ * valuationInProof_2 ^ k
theorem Hom.mul {k l : ℕ} {F G : frameInProof → ℂ} (a : Hom O N k F) (b : Hom O N l G) : Hom O N (k + l) (F * G) := by
  obtain ⟨φ, a, rfl⟩ := a
  obtain ⟨ψ, b, rfl⟩ := b
  exact ⟨_, mul_mem a b, by ring⟩
theorem Hom.pow {k : ℕ} {F : frameInProof → ℂ} (a : Hom O N k F) (n : ℕ) : Hom O N (k * n) (F ^ n) := by
  obtain ⟨φ, a, rfl⟩ := a
  exact ⟨_, pow_mem a n, by ring⟩
theorem Hom.mprInProof {ι : Type} {k : ℕ} {s : Finset ι} {F : ι → frameInProof → ℂ} (h : ∀ i ∈ s, Hom O N k (F i)) :
    Hom O N k (∑ i ∈ s, F i) := by
  choose! φ a b using h
  exact ⟨_, sum_mem a, by rw [Finset.sum_mul]; exact Finset.sum_congr rfl b⟩
theorem Hom.coeff {ι : Type} {k : ℕ} {s : Finset ι} {F : ι → frameInProof → ℂ} (h : ∀ i ∈ s, Hom O N k (F i)) (n : ℕ) :
    Hom O N (k * (s.card - n)) ((∏ i ∈ s, (X + C (F i))).coeff n) := by
  by_cases l : n ≤ s.card
  · rw [Finset.prod_X_add_C_coeff _ _ l]
    refine Hom.mprInProof fun t ht => ?_
    obtain ⟨t1, t2⟩ := Finset.mem_powersetCard.1 ht
    choose! φ a b using h
    refine ⟨_, prod_mem fun i hi => a i (t1 hi), ?_⟩
    rw [Finset.prod_congr rfl fun i hi => b i (t1 hi), Finset.prod_mul_distrib, Finset.prod_const, t2, pow_mul]
  · refine ⟨0, zero_mem _, (coeff_eq_zero_of_natDegree_lt ((natDegree_prod_le _ _).trans_lt ?_)).trans (by simp)⟩
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_lt (by simpa using l)
    compute_degree
theorem Hom.powerSeriesEqTeichmuller {k : ℕ} {F : frameInProof → ℂ} (a : Hom O N (6 * k) F) : F ∈ subringInProof_51 O N := by
  obtain ⟨φ, a, rfl⟩ := a
  obtain ⟨d, -, h⟩ := powerSeriesEqModularForm N (zero_lt_one.trans Fact.out)
  rw [pow_mul]
  refine mul_mem a (pow_mem ?_ k)
  convert frameMemSubring_2 (O := O) h (by simp) using 1
  funext P
  have : (π : ℂ) ≠ 0 := by simp
  rw [Pi.pow_apply, valuationInProof_2, div_pow, P.metricStrictBound, periodPairEqModularForm]; field_simp
theorem frameInProof_65 : Hom O N 2 frameInProof.c₄ := by
  obtain ⟨d, h⟩ := modularFormGt N (zero_lt_one.trans Fact.out)
  exact ⟨_, frameMemSubring_2 h (by simp), funext fun P => by simp only [frameInProof.c₄, periodPairEqModularForm_2, Pi.mul_apply, Pi.pow_apply, valuationInProof_2]; ring⟩
theorem frameInProof_62 : Hom O N 3 frameInProof.c₆ := by
  obtain ⟨d, h⟩ := modularFormGt_2 N (zero_lt_one.trans Fact.out)
  exact ⟨_, frameMemSubring_2 h (by simp), funext fun P => by simp only [frameInProof.c₆, periodPairEqModularForm_3, Pi.mul_apply, Pi.pow_apply, valuationInProof_2]; ring⟩
end
end LargeGaloisImage.A
