module
public import P.EllipticGaloisImages.WeierstrassPFunction.PowEqOne
public import P.EllipticGaloisImages.WeierstrassPFunction.WeierstrassPIdentity3
public import P.EllipticGaloisImages.WeierstrassPFunction.EvalIdentity
public import P.EllipticGaloisImages.WeierstrassPFunction.LEqPow
public import P.EllipticGaloisImages.WeierstrassPFunction.OneLePow
import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass
import P.EllipticGaloisImages.WeierstrassPFunction.LatticeDivTwoNotMemLattice
import P.EllipticGaloisImages.WeierstrassPFunction.LatticeToAddSubgroup

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

section DepSubalgebraEndDegreeDepData

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

private noncomputable def finrankBound (x : K) : IsLocalRing.ResidueField v.valuationSubring :=
  if h : x ∈ v.valuationSubring then IsLocalRing.residue _ ⟨x, h⟩ else 0

private lemma finrankBoundEqIsLocalRing {x : K} (h : x ∈ v.valuationSubring) :
    finrankBound v x = IsLocalRing.residue _ ⟨x, h⟩ := by
  simp only [finrankBound, h, ↓reduceDIte]

private lemma finrankBoundIdentity_42 {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    finrankBound v (x + y) = finrankBound v x + finrankBound v y := by
  rw [finrankBoundEqIsLocalRing v (add_mem hx hy), finrankBoundEqIsLocalRing v hx, finrankBoundEqIsLocalRing v hy, ← map_add]; rfl

private lemma finrankBoundIdentity_55 {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    finrankBound v (x - y) = finrankBound v x - finrankBound v y := by
  rw [finrankBoundEqIsLocalRing v (sub_mem hx hy), finrankBoundEqIsLocalRing v hx, finrankBoundEqIsLocalRing v hy, ← map_sub]; rfl

private lemma finrankBoundIdentity_34 {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    finrankBound v (x * y) = finrankBound v x * finrankBound v y := by
  rw [finrankBoundEqIsLocalRing v (mul_mem hx hy), finrankBoundEqIsLocalRing v hx, finrankBoundEqIsLocalRing v hy, ← map_mul]; rfl

private lemma isLocalRingIdentity_2 {x : K} (hx : x ∈ v.valuationSubring) (n : ℕ) :
    finrankBound v (x ^ n) = finrankBound v x ^ n := by
  rw [finrankBoundEqIsLocalRing v (pow_mem hx n), finrankBoundEqIsLocalRing v hx, ← map_pow]; rfl

private lemma finrankBoundEqP : finrankBound v (1 : K) = 1 := by
  rw [finrankBoundEqIsLocalRing v (one_mem _), ← map_one (IsLocalRing.residue v.valuationSubring)]; rfl

private lemma finrankBoundIdentity_20 {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ t ∈ s, f t ∈ v.valuationSubring) : finrankBound v (∑ t ∈ s, f t) = ∑ t ∈ s, finrankBound v (f t) := by
  rw [finrankBoundEqIsLocalRing v (sum_mem hf)]
  have : (⟨∑ t ∈ s, f t, sum_mem hf⟩ : v.valuationSubring) =
      ∑ t ∈ s.attach, ⟨f t, hf t t.2⟩ := Subtype.ext (by simp [Finset.sum_attach s f])
  rw [this, map_sum, ← Finset.sum_attach s (fun t ↦ finrankBound v (f t))]
  exact Finset.sum_congr rfl fun t _ ↦ (finrankBoundEqIsLocalRing v (hf t t.2)).symm

private lemma isUnitMemValuationSubringIff {x : K} (h : v x = 1) :
    IsUnit (⟨x, (v.mem_valuationSubring_iff x).2 h.le⟩ : v.valuationSubring) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h
  exact (Units.mkOfMulEqOne _ ⟨x⁻¹, (v.mem_valuationSubring_iff _).2 (by simp [h])⟩
    (Subtype.ext (mul_inv_cancel₀ hx0))).isUnit

private lemma resultantNeZero_2 {x : K} (h : v x = 1) : finrankBound v x ≠ 0 := by
  rw [finrankBoundEqIsLocalRing v ((v.mem_valuationSubring_iff x).2 h.le)]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (isUnitMemValuationSubringIff v h)

private lemma finrankBoundEqZero {x : K} (h : v x < 1) : finrankBound v x = 0 := by
  rw [finrankBoundEqIsLocalRing v ((v.mem_valuationSubring_iff x).2 h.le)]
  by_contra hNeInProof
  obtain ⟨u, hu⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hNeInProof).exists_right_inv
  have h1 : v x * v (u : K) = 1 := by
    simpa using congrArg (fun y : v.valuationSubring ↦ v (y : K)) hu
  have hu1 : v (u : K) ≤ 1 := u.2
  exact absurd h1 ((mul_le_of_le_one_right zero_le hu1).trans_lt h).ne

private lemma finrankBoundIdentity_53 {x y : K} (hx : x ∈ v.valuationSubring) (hy : v y = 1) :
    finrankBound v (x / y) = finrankBound v x / finrankBound v y := by
  have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hy
  have hxy : x / y ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, hy, div_one]; exact hx
  rw [eq_div_iff (resultantNeZero_2 v hy), ← finrankBoundIdentity_34 v hxy ((v.mem_valuationSubring_iff y).2 hy.le),
    div_mul_cancel₀ x hy0]

private lemma valuationSubringMembership_11 {x y : K} (hx : x ∈ v.valuationSubring) (hy : v y = 1) :
    x / y ∈ v.valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff, map_div₀, hy, div_one]; exact hx

private lemma valuationSubringEqFinrankBound {ι : Type*} (a c d : ι → K) (s : Finset ι) (x : K)
    (ha : ∀ t ∈ s, a t ∈ v.valuationSubring) (hc : ∀ t ∈ s, c t ∈ v.valuationSubring)
    (hd : ∀ t ∈ s, d t ∈ v.valuationSubring) (hx : x ∈ v.valuationSubring)
    (hxa : ∀ t ∈ s, v (x - a t) = 1) :
    corollariesInProof_105 a c d s x ∈ v.valuationSubring ∧
      finrankBound v (corollariesInProof_105 a c d s x) = corollariesInProof_105 (fun t ↦ finrankBound v (a t)) (fun t ↦ finrankBound v (c t))
        (fun t ↦ finrankBound v (d t)) s (finrankBound v x) := by
  have hT : ∀ t ∈ s, c t / (x - a t) ^ 2 + d t / (x - a t) ∈ v.valuationSubring ∧
      finrankBound v (c t / (x - a t) ^ 2 + d t / (x - a t)) =
        finrankBound v (c t) / (finrankBound v x - finrankBound v (a t)) ^ 2 + finrankBound v (d t) / (finrankBound v x - finrankBound v (a t)) := by
    intro t ht
    have h1 := hxa t ht
    have h2 : v ((x - a t) ^ 2) = 1 := by rw [map_pow, h1, one_pow]
    have m1 := valuationSubringMembership_11 v (hc t ht) h2
    have prodEqMul := valuationSubringMembership_11 v (hd t ht) h1
    refine ⟨add_mem m1 prodEqMul, ?_⟩
    rw [finrankBoundIdentity_42 v m1 prodEqMul, finrankBoundIdentity_53 v (hc t ht) h2, finrankBoundIdentity_53 v (hd t ht) h1,
      isLocalRingIdentity_2 v (sub_mem hx (ha t ht)), finrankBoundIdentity_55 v hx (ha t ht)]
  have hS := sum_mem fun t ht ↦ (hT t ht).1
  simp only [corollariesInProof_105]
  refine ⟨add_mem hx hS, ?_⟩
  rw [finrankBoundIdentity_42 v hx hS, finrankBoundIdentity_20 v s _ fun t ht ↦ (hT t ht).1]
  exact congrArg _ (Finset.sum_congr rfl fun t ht ↦ (hT t ht).2)

end DepSubalgebraEndDegreeDepData

private noncomputable def toK (K : Subfield ℂ) (w : ℂ) : K := if h : w ∈ K then ⟨w, h⟩ else 0

private lemma noIndexEqOfNat_2 {K : Subfield ℂ} (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n) : K) : ℂ) = OfNat.ofNat n := rfl

private lemma toKIdentity_3 {K : Subfield ℂ} {w : ℂ} (h : w ∈ K) : toK K w = ⟨w, h⟩ := by
  simp [toK, h]

private lemma toKEqW {K : Subfield ℂ} {w : ℂ} (h : w ∈ K) : (toK K w : ℂ) = w := by
  simp [toK, h]

private lemma corollariesEq_9 {K : Subfield ℂ} (a c d : ℂ → K) (s : Finset ℂ) (x : K) :
    ((corollariesInProof_105 a c d s x : K) : ℂ) = corollariesInProof_105 (fun t ↦ (a t : ℂ)) (fun t ↦ (c t : ℂ))
      (fun t ↦ (d t : ℂ)) s x := by
  simp [corollariesInProof_105]

private lemma sumCongrEq_2 {ι k : Type*} [Field k] {a c d a' c' d' : ι → k} {s : Finset ι} (x : k)
    (h : ∀ t ∈ s, a t = a' t ∧ c t = c' t ∧ d t = d' t) :
    corollariesInProof_105 a c d s x = corollariesInProof_105 a' c' d' s x := by
  simp only [corollariesInProof_105]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨h1, h2, h3⟩ := h t ht
  rw [h1, h2, h3]

private lemma weierstrassPIdentity_26 (M : PeriodPair) {t u : ℂ}
    (h : t - u ∈ M.lattice ∨ t + u ∈ M.lattice) : M.weierstrassP t = M.weierstrassP u := by
  rcases h with h | h
  · have e : M.weierstrassP (u + (t - u)) = M.weierstrassP u := M.weierstrassP_add_coe u ⟨t - u, h⟩
    rwa [add_sub_cancel] at e
  · have e : M.weierstrassP (-u + (t + u)) = M.weierstrassP (-u) :=
      M.weierstrassP_add_coe (-u) ⟨t + u, h⟩
    rwa [show -u + (t + u) = t by ring, M.weierstrassP_neg] at e


private structure SubmoduleNumberFieldCondition (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (m : ℕ) :
    Prop where
  h2 : v 2 = 1
  h3 : v 3 = 1
  hg₂ : M.g₂ ∈ K
  hg₃ : M.g₃ ∈ K
  hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1
  hOneBound_7 : v ⟨M.g₃, hg₃⟩ ≤ 1
  hΔ : corollariesInProof_11 M = 1
  hm0 : 0 < m
  hm : v (m : K) = 1
  hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
    M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K

private noncomputable def pXImpl (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  toK K (M.weierstrassP t)

private noncomputable def toKInProof (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  (4 * pXImpl M K t ^ 3 - toK K M.g₂ * pXImpl M K t - toK K M.g₃) / 2

private noncomputable def sumInProof (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  (12 * pXImpl M K t ^ 2 - toK K M.g₂) / 4

section Torsion

variable {M : PeriodPair} {K : Subfield ℂ} {v : Valuation K ℝ≥0} {m : ℕ}

private lemma weierstrassPIdentity_23 (H : SubmoduleNumberFieldCondition M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : (pXImpl M K t : ℂ) = M.weierstrassP t :=
  toKEqW (H.hK t htm ht).1

private lemma valuationSubringMembership_10 (H : SubmoduleNumberFieldCondition M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : pXImpl M K t ∈ v.valuationSubring :=
  oneBound_207 M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.hOneBound_7 H.hm H.hK
    (a := ⟨t, htm⟩) ht

private lemma subEqOne_10 (H : SubmoduleNumberFieldCondition M K v m) {t u : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) (hum : (m : ℂ) * u ∈ M.lattice) (hu : u ∉ M.lattice)
    (h₁ : t - u ∉ M.lattice) (h₂ : t + u ∉ M.lattice) : v (pXImpl M K t - pXImpl M K u) = 1 :=
  subEqOne_7 M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.hOneBound_7 H.hΔ H.hm H.hK
    (a := ⟨t, htm⟩) (b := ⟨u, hum⟩) ht hu h₁ h₂

private lemma corollariesEq_5 (M : PeriodPair) (K : Subfield ℂ) {t u : ℂ}
    (h : t - u ∈ M.lattice ∨ t + u ∈ M.lattice) : pXImpl M K t = pXImpl M K u := by
  simp only [pXImpl, weierstrassPIdentity_26 M h]

private lemma finrankBoundIffLattice (H : SubmoduleNumberFieldCondition M K v m) {t u : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) (hum : (m : ℂ) * u ∈ M.lattice) (hu : u ∉ M.lattice) :
    finrankBound v (pXImpl M K t) = finrankBound v (pXImpl M K u) ↔ t - u ∈ M.lattice ∨ t + u ∈ M.lattice := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [corollariesEq_5 M K h]⟩
  by_contra hn
  push Not at hn
  apply resultantNeZero_2 v (subEqOne_10 H htm ht hum hu hn.1 hn.2)
  rw [finrankBoundIdentity_55 v (valuationSubringMembership_10 H htm ht) (valuationSubringMembership_10 H hum hu), h, sub_self]

private lemma toKMemValuationSubring_3 (H : SubmoduleNumberFieldCondition M K v m) : toK K M.g₂ ∈ v.valuationSubring := by
  rw [toKIdentity_3 H.hg₂]; exact H.hv₂

private lemma toKMemValuationSubring_5 (H : SubmoduleNumberFieldCondition M K v m) : toK K M.g₃ ∈ v.valuationSubring := by
  rw [toKIdentity_3 H.hg₃]; exact H.hOneBound_7

private lemma valuationEqOne_95 (H : SubmoduleNumberFieldCondition M K v m) : v (4 : K) = 1 := by
  rw [show (4 : K) = 2 * 2 by norm_num, map_mul, H.h2, one_mul]

private lemma toKMemValuationSubring (H : SubmoduleNumberFieldCondition M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : toKInProof M K t ∈ v.valuationSubring := by
  have hx := valuationSubringMembership_10 H htm ht
  refine valuationSubringMembership_11 v (sub_mem (sub_mem (mul_mem (ofNat_mem _ 4) (pow_mem hx 3))
    (mul_mem (toKMemValuationSubring_3 H) hx)) (toKMemValuationSubring_5 H)) H.h2

private lemma sumMemValuationSubring_2 (H : SubmoduleNumberFieldCondition M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : sumInProof M K t ∈ v.valuationSubring := by
  have hx := valuationSubringMembership_10 H htm ht
  exact valuationSubringMembership_11 v (sub_mem (mul_mem (ofNat_mem _ 12) (pow_mem hx 2)) (toKMemValuationSubring_3 H))
    (valuationEqOne_95 H)

private lemma finrankBoundDistinct (H : SubmoduleNumberFieldCondition M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : finrankBound v (toKInProof M K t) ≠ 0 ∨ finrankBound v (sumInProof M K t) ≠ 0 := by
  by_cases h2t : 2 * t ∈ M.lattice
  · right
    apply resultantNeZero_2 v
    have h := powEqOne_27 M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.hOneBound_7 H.hΔ H.hK
      (a := ⟨t, htm⟩) ht h2t
    rw [sumInProof, map_div₀, valuationEqOne_95 H, div_one, toKIdentity_3 H.hg₂]
    exact h
  · left
    apply resultantNeZero_2 v
    have hY := oneIdentity_148 M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.hOneBound_7 H.hΔ H.hm
      H.hK (a := ⟨t, htm⟩) ht h2t
    have hLocGt : (derivWeierstrassPInProof_2 M K m ⟨t, htm⟩ : ℂ) = M.derivWeierstrassP t := by
      simp [derivWeierstrassPInProof_2, (H.hK t htm ht).2]
    have hnum : 4 * pXImpl M K t ^ 3 - toK K M.g₂ * pXImpl M K t - toK K M.g₃ =
        derivWeierstrassPInProof_2 M K m ⟨t, htm⟩ ^ 2 := by
      apply Subtype.ext
      push_cast
      rw [hLocGt, weierstrassPIdentity_23 H htm ht, toKEqW H.hg₂, toKEqW H.hg₃, M.derivWeierstrassP_sq t ht]
      rfl
    rw [toKInProof, map_div₀, H.h2, div_one, hnum, map_pow, hY, one_pow]

end Torsion

section toKInProof_4

variable {M : PeriodPair} {K : Subfield ℂ} {v : Valuation K ℝ≥0} {m : ℕ} {Λ : PeriodPair}
  {s : Finset ℂ}

private lemma mulMemLattice_7 (hs : LatticeCondition M Λ s) (hms : s.card + 1 ∣ m) {t : ℂ}
    (ht : t ∈ s) : (m : ℂ) * t ∈ M.lattice ∧ t ∉ M.lattice := by
  refine ⟨?_, (hs.2.1 t ht).2⟩
  obtain ⟨q, hq⟩ := hms
  have h := M.lattice.smul_mem (q : ℤ) (latticeToAddSubgroup M Λ s hs t (hs.2.1 t ht).1)
  rw [zsmul_eq_mul] at h
  convert h using 1
  rw [hq]
  push_cast
  ring

private noncomputable def toKInProof_3 (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) : K :=
  toK K M.g₂ + ∑ t ∈ s, (60 * pXImpl M K t ^ 2 - 5 * toK K M.g₂)

private noncomputable def toKInProof_2 (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) : K :=
  toK K M.g₃ + ∑ t ∈ s, (140 * pXImpl M K t ^ 3 - 21 * toK K M.g₂ * pXImpl M K t - 14 * toK K M.g₃)

private lemma toKIdentity_2 (H : SubmoduleNumberFieldCondition M K v m) (hs : LatticeCondition M Λ s) (hms : s.card + 1 ∣ m) :
    (toKInProof_3 M K s : ℂ) = Λ.g₂ := by
  rw [weierstrassPIdentity_2 hs, toKInProof_3]
  push_cast
  rw [toKEqW H.hg₂]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := mulMemLattice_7 hs hms ht
  rw [weierstrassPIdentity_23 H htm ht']
  rfl

private lemma toKIdentity (H : SubmoduleNumberFieldCondition M K v m) (hs : LatticeCondition M Λ s)
    (hms : s.card + 1 ∣ m) : (toKInProof_2 M K s : ℂ) = Λ.g₃ := by
  rw [weierstrassPIdentity_3 hs, toKInProof_2]
  push_cast
  rw [toKEqW H.hg₃]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := mulMemLattice_7 hs hms ht
  rw [weierstrassPIdentity_23 H htm ht', toKEqW H.hg₂]
  rfl

private lemma toKMemValuationSubring_4 (H : SubmoduleNumberFieldCondition M K v m) (hs : LatticeCondition M Λ s) (hms : s.card + 1 ∣ m) :
    toKInProof_3 M K s ∈ v.valuationSubring := by
  refine add_mem (toKMemValuationSubring_3 H) (sum_mem fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := mulMemLattice_7 hs hms ht
  exact sub_mem (mul_mem (ofNat_mem _ 60) (pow_mem (valuationSubringMembership_10 H htm ht') 2))
    (mul_mem (ofNat_mem _ 5) (toKMemValuationSubring_3 H))

private lemma toKMemValuationSubring_2 (H : SubmoduleNumberFieldCondition M K v m) (hs : LatticeCondition M Λ s)
    (hms : s.card + 1 ∣ m) : toKInProof_2 M K s ∈ v.valuationSubring := by
  refine add_mem (toKMemValuationSubring_5 H) (sum_mem fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := mulMemLattice_7 hs hms ht
  have hx := valuationSubringMembership_10 H htm ht'
  exact sub_mem (sub_mem (mul_mem (ofNat_mem _ 140) (pow_mem hx 3))
    (mul_mem (mul_mem (ofNat_mem _ 21) (toKMemValuationSubring_3 H)) hx)) (mul_mem (ofNat_mem _ 14) (toKMemValuationSubring_5 H))

private noncomputable def toKSum (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) (z : ℂ) : K :=
  corollariesInProof_105 (pXImpl M K) (toKInProof M K) (sumInProof M K) s (pXImpl M K z)

private lemma subEqOne_18 (H : SubmoduleNumberFieldCondition M K v m) (hs : LatticeCondition M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (hzmImpl : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) {t : ℂ}
    (ht : t ∈ s) : v (pXImpl M K z - pXImpl M K t) = 1 := by
  obtain ⟨htm, ht'⟩ := mulMemLattice_7 hs hms ht
  have hMorGtIdentity := (hs.2.1 t ht).1
  exact subEqOne_10 H hzmImpl (fun h ↦ hz (hs.1 h)) htm ht'
    (fun h ↦ hz (by simpa using add_mem (hs.1 h) hMorGtIdentity))
    (fun h ↦ hz (by simpa using sub_mem (hs.1 h) hMorGtIdentity))

private lemma toKSumEqWeierstrassP (H : SubmoduleNumberFieldCondition M K v m) (hs : LatticeCondition M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (hzmImpl : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) :
    (toKSum M K s z : ℂ) = Λ.weierstrassP z := by
  have hzMImpl : z ∉ M.lattice := fun h ↦ hz (hs.1 h)
  have hNeInProof : ∀ t ∈ s, M.weierstrassP z ≠ M.weierstrassP t := fun t ht h ↦ by
    have hvImpl := subEqOne_18 H hs hms hzmImpl hz ht
    rw [show pXImpl M K z = pXImpl M K t by simp only [pXImpl, h], sub_self, map_zero] at hvImpl
    exact zero_ne_one hvImpl
  rw [weierstrassPIdentity_11 hs hzMImpl hNeInProof, toKSum, corollariesEq_9, weierstrassPIdentity_23 H hzmImpl hzMImpl]
  refine sumCongrEq_2 _ fun t ht ↦ ?_
  obtain ⟨htm, ht'⟩ := mulMemLattice_7 hs hms ht
  refine ⟨weierstrassPIdentity_23 H htm ht', ?_, ?_⟩
  · rw [toKInProof]
    push_cast
    rw [weierstrassPIdentity_23 H htm ht', toKEqW H.hg₂, toKEqW H.hg₃]
    rfl
  · rw [sumInProof]
    push_cast
    rw [weierstrassPIdentity_23 H htm ht', toKEqW H.hg₂]
    rfl

private lemma toKSumEqFinrankBound (H : SubmoduleNumberFieldCondition M K v m) (hs : LatticeCondition M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (hzmImpl : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) :
    toKSum M K s z ∈ v.valuationSubring ∧ finrankBound v (toKSum M K s z) =
      corollariesInProof_105 (fun t ↦ finrankBound v (pXImpl M K t)) (fun t ↦ finrankBound v (toKInProof M K t)) (fun t ↦ finrankBound v (sumInProof M K t)) s
        (finrankBound v (pXImpl M K z)) :=
  valuationSubringEqFinrankBound v _ _ _ s _
    (fun _ ht ↦ valuationSubringMembership_10 H (mulMemLattice_7 hs hms ht).1 (mulMemLattice_7 hs hms ht).2)
    (fun _ ht ↦ toKMemValuationSubring H (mulMemLattice_7 hs hms ht).1 (mulMemLattice_7 hs hms ht).2)
    (fun _ ht ↦ sumMemValuationSubring_2 H (mulMemLattice_7 hs hms ht).1 (mulMemLattice_7 hs hms ht).2)
    (valuationSubringMembership_10 H hzmImpl fun h ↦ hz (hs.1 h)) fun _ ht ↦ subEqOne_18 H hs hms hzmImpl hz ht

end toKInProof_4

private lemma evalNeErase {ι k : Type*} [Field k] (a c d : ι → k) (s : Finset ι) {x : k}
    (hx : ∀ t ∈ s, x ≠ a t) : (corollariesInProof_46 a s).eval x ≠ 0 ∧
      corollariesInProof_105 a c d s x = (eraseInProof_2 a c d s).eval x / (corollariesInProof_46 a s).eval x := by
  have hD : (corollariesInProof_46 a s).eval x ≠ 0 := by
    simp only [corollariesInProof_46, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.2 fun t ht ↦ pow_ne_zero _ (sub_ne_zero.2 (hx t ht))
  exact ⟨hD, by rw [evalIdentity_181 a c d s hx, mul_div_cancel_left₀ _ hD]⟩

private lemma weierstrassPEqPow_2 {K : Subfield ℂ} (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (h3 : v 3 = 1) {G₂ G₃ : K} (hG₂ : v G₂ ≤ 1) (hOneBound_47 : v G₃ ≤ 1) (hD : G₂ ^ 3 - 27 * G₃ ^ 2 ≠ 0) :
    ∃ (k₀ : Fin 3) (e : ℕ) (C : K → K → K), 0 < e ∧ e ≤ 3 ∧ 1 ≤ v (C G₂ G₃) ∧
      ∀ (Λ : PeriodPair) (g₂ g₃ w : K) (z : ℂ), (g₂ : ℂ) = Λ.g₂ → (g₃ : ℂ) = Λ.g₃ →
        (w : ℂ) = Λ.weierstrassP z → weierstrassPInProof_3 k₀ Λ z = ((C g₂ g₃ * w ^ e : K) : ℂ) := by
  rcases oneLePow_16 v h2 h3 hG₂ hOneBound_47 hD with h | h
  · refine ⟨1, 2, fun g₂ g₃ ↦ (12 * g₂) ^ 2 / (((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728), by norm_num,
      by norm_num, h, fun Λ g₂ g₃ w z hg₂ hg₃ hw ↦ ?_⟩
    simp only [weierstrassPInProof_3]
    push_cast [noIndexEqOfNat_2]
    rw [hg₂, hg₃, hw]
    ring
  · refine ⟨2, 3, fun g₂ g₃ ↦ 216 * g₃ / (((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728), by norm_num,
      le_rfl, h, fun Λ g₂ g₃ w z hg₂ hg₃ hw ↦ ?_⟩
    simp only [weierstrassPInProof_3]
    push_cast [noIndexEqOfNat_2]
    rw [hg₂, hg₃, hw]
    ring

private lemma cardLeImage_3 {β : Type*} [DecidableEq β] {Z : Finset ℂ}
    {L : Submodule ℤ ℂ} (f : ℂ → β) (hZIdentity : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ L → z = z')
    (hf : ∀ z ∈ Z, ∀ z' ∈ Z, f z = f z' → z - z' ∈ L ∨ z + z' ∈ L) :
    Z.card ≤ 2 * (Z.image f).card := by
  refine Finset.card_le_mul_card_image Z 2 fun b hb ↦ ?_
  obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hb
  have hsub : Z.filter (fun x ↦ f x = f z₀) ⊆ {z₀} ∪ Z.filter (fun x ↦ x + z₀ ∈ L) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hf x hx.1 z₀ hz₀ hx.2 with h | h
    · simp [hZIdentity x hx.1 z₀ hz₀ h]
    · simp [hx.1, h]
  have h1 : (Z.filter (fun x ↦ x + z₀ ∈ L)).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy ↦ by
    rw [Finset.mem_filter] at hx hy
    exact hZIdentity x hx.1 y hy.1 (by simpa using sub_mem hx.2 hy.2)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ({z₀} : Finset ℂ).card + _ := Finset.card_union_le _ _
    _ ≤ 2 := by rw [Finset.card_singleton]; omega

theorem unionIdentity_18 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1) (h3 : v 3 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (hOneBound_7 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : corollariesInProof_11 M = 1) {m : ℕ} (hm0 : 0 < m) (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : LatticeCondition M Λ₁ s₁) (hs₂ : LatticeCondition M Λ₂ s₂) (hm₁ : s₁.card + 1 ∣ m)
    (hm₂ : s₂.card + 1 ∣ m) (Z : Finset ℂ) (complexInProof_15 : ∀ z ∈ Z, (m : ℂ) * z ∈ M.lattice)
    (dependsOnInProof_15 : ∀ z ∈ Z, z ∉ Λ₁.lattice) (hZNotMemLattice : ∀ z ∈ Z, z ∉ Λ₂.lattice)
    (hZIdentity : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ M.lattice → z = z')
    (hZc : 12 * (s₁.card + s₂.card + 1) < Z.card)
    (hcong : ∀ (k : Fin 3), ∀ z ∈ Z, ∀ (h₁ : weierstrassPInProof_3 k Λ₁ z ∈ K)
      (h₂ : weierstrassPInProof_3 k Λ₂ z ∈ K), v (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1) :
    ∃ (k : Type) (_ : Field k) (a c d : ℂ → k) (e : ℕ) (l : k), 0 < e ∧ l ≠ 0 ∧ (2 : k) ≠ 0 ∧
      C l * eraseInProof_2 a c d s₁ ^ e * corollariesInProof_46 a s₂ ^ e = C l * eraseInProof_2 a c d s₂ ^ e * corollariesInProof_46 a s₁ ^ e ∧
      (∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u ↔ (t - u ∈ M.lattice ∨ t + u ∈ M.lattice)) ∧
      (∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u → c t = c u ∧ d t = d u) ∧
      (∀ t ∈ s₁ ∪ s₂, c t ≠ 0 ∨ d t ≠ 0) := by
  have H : SubmoduleNumberFieldCondition M K v m := ⟨h2, h3, hg₂, hg₃, hv₂, hOneBound_7, hΔ, hm0, hm, hK⟩
  have hZM : ∀ z ∈ Z, z ∉ M.lattice := fun z hz h ↦ dependsOnInProof_15 z hz (hs₁.1 h)
  have hu : ∀ t ∈ s₁ ∪ s₂, (m : ℂ) * t ∈ M.lattice ∧ t ∉ M.lattice := fun t ht ↦ by
    rcases Finset.mem_union.1 ht with ht | ht
    exacts [mulMemLattice_7 hs₁ hm₁ ht, mulMemLattice_7 hs₂ hm₂ ht]
  have hPowBound_73 : toKInProof_3 M K s₁ ^ 3 - 27 * toKInProof_2 M K s₁ ^ 2 ≠ 0 := fun h ↦ by
    apply (latticeDivTwoNotMemLattice derivWeierstrassPDerivWeierstrass Λ₁).1
    have h' := congrArg (fun x : K ↦ (x : ℂ)) h
    push_cast [noIndexEqOfNat_2] at h'
    rw [toKIdentity_2 H hs₁ hm₁, toKIdentity H hs₁ hm₁] at h'
    exact h'
  obtain ⟨k₀, e, C, he0, hExpIdentity_2, hC, hW⟩ :=
    weierstrassPEqPow_2 v h2 h3 (toKMemValuationSubring_4 H hs₁ hm₁) (toKMemValuationSubring_2 H hs₁ hm₁) hPowBound_73
  obtain ⟨B, hB₁, hB₂, htargetInProof⟩ : ∃ B : K, v (C (toKInProof_3 M K s₁) (toKInProof_2 M K s₁)) ≤ v B ∧
      v (C (toKInProof_3 M K s₂) (toKInProof_2 M K s₂)) ≤ v B ∧
      (B = C (toKInProof_3 M K s₁) (toKInProof_2 M K s₁) ∨ B = C (toKInProof_3 M K s₂) (toKInProof_2 M K s₂)) := by
    by_cases h : v (C (toKInProof_3 M K s₂) (toKInProof_2 M K s₂)) ≤ v (C (toKInProof_3 M K s₁) (toKInProof_2 M K s₁))
    exacts [⟨_, le_rfl, h, Or.inl rfl⟩, ⟨_, (not_le.1 h).le, le_rfl, Or.inr rfl⟩]
  have hB1 : 1 ≤ v B := hC.trans hB₁
  have hB0 : B ≠ 0 := fun h ↦ by simp [h] at hB1
  have hOneBound_30 : v B⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hB1
  have hL : ∀ C' : K, v C' ≤ v B → B⁻¹ * C' ∈ v.valuationSubring := fun C' h ↦ by
    rw [Valuation.mem_valuationSubring_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ h zero_le
  have hkeyImpl : ∀ z ∈ Z, finrankBound v (B⁻¹ * C (toKInProof_3 M K s₁) (toKInProof_2 M K s₁)) *
      (eraseInProof_2 (fun t ↦ finrankBound v (pXImpl M K t)) (fun t ↦ finrankBound v (toKInProof M K t)) (fun t ↦ finrankBound v (sumInProof M K t))
        s₁).eval (finrankBound v (pXImpl M K z)) ^ e *
      (corollariesInProof_46 (fun t ↦ finrankBound v (pXImpl M K t)) s₂).eval (finrankBound v (pXImpl M K z)) ^ e =
      finrankBound v (B⁻¹ * C (toKInProof_3 M K s₂) (toKInProof_2 M K s₂)) *
      (eraseInProof_2 (fun t ↦ finrankBound v (pXImpl M K t)) (fun t ↦ finrankBound v (toKInProof M K t)) (fun t ↦ finrankBound v (sumInProof M K t))
        s₂).eval (finrankBound v (pXImpl M K z)) ^ e *
      (corollariesInProof_46 (fun t ↦ finrankBound v (pXImpl M K t)) s₁).eval (finrankBound v (pXImpl M K z)) ^ e := by
    intro z hz
    have hzmImpl := complexInProof_15 z hz
    obtain ⟨hR₁, hr₁⟩ := toKSumEqFinrankBound H hs₁ hm₁ hzmImpl (dependsOnInProof_15 z hz)
    obtain ⟨hR₂, hr₂⟩ := toKSumEqFinrankBound H hs₂ hm₂ hzmImpl (hZNotMemLattice z hz)
    have hw₁ := hW Λ₁ _ _ _ z (toKIdentity_2 H hs₁ hm₁) (toKIdentity H hs₁ hm₁)
      (toKSumEqWeierstrassP H hs₁ hm₁ hzmImpl (dependsOnInProof_15 z hz))
    have hw₂ := hW Λ₂ _ _ _ z (toKIdentity_2 H hs₂ hm₂) (toKIdentity H hs₂ hm₂)
      (toKSumEqWeierstrassP H hs₂ hm₂ hzmImpl (hZNotMemLattice z hz))
    have hlt := hcong k₀ z hz (hw₁ ▸ SetLike.coe_mem _) (hw₂ ▸ SetLike.coe_mem _)
    have e₁ : ∀ h, (⟨weierstrassPInProof_3 k₀ Λ₁ z, h⟩ : K) =
        C (toKInProof_3 M K s₁) (toKInProof_2 M K s₁) * toKSum M K s₁ z ^ e := fun _ ↦ Subtype.ext hw₁
    have e₂ : ∀ h, (⟨weierstrassPInProof_3 k₀ Λ₂ z, h⟩ : K) =
        C (toKInProof_3 M K s₂) (toKInProof_2 M K s₂) * toKSum M K s₂ z ^ e := fun _ ↦ Subtype.ext hw₂
    rw [e₁, e₂] at hlt
    have hlt' : v (B⁻¹ * C (toKInProof_3 M K s₁) (toKInProof_2 M K s₁) * toKSum M K s₁ z ^ e -
        B⁻¹ * C (toKInProof_3 M K s₂) (toKInProof_2 M K s₂) * toKSum M K s₂ z ^ e) < 1 := by
      rw [mul_assoc B⁻¹, mul_assoc B⁻¹, ← mul_sub, map_mul]
      exact (mul_le_of_le_one_left zero_le hOneBound_30).trans_lt hlt
    have m₁ := mul_mem (hL _ hB₁) (pow_mem hR₁ e)
    have m₂ := mul_mem (hL _ hB₂) (pow_mem hR₂ e)
    have heq := finrankBoundEqZero v hlt'
    rw [finrankBoundIdentity_55 v m₁ m₂, sub_eq_zero, finrankBoundIdentity_34 v (hL _ hB₁) (pow_mem hR₁ e),
      finrankBoundIdentity_34 v (hL _ hB₂) (pow_mem hR₂ e), isLocalRingIdentity_2 v hR₁, isLocalRingIdentity_2 v hR₂, hr₁, hr₂] at heq
    have hx : ∀ {s' : Finset ℂ} {Λ' : PeriodPair}, LatticeCondition M Λ' s' → s'.card + 1 ∣ m →
        z ∉ Λ'.lattice → ∀ t ∈ s', finrankBound v (pXImpl M K z) ≠ finrankBound v (pXImpl M K t) := by
      intro s' Λ' hs' hm' hEmbedding_2 t ht h
      obtain ⟨htm, ht'⟩ := mulMemLattice_7 hs' hm' ht
      apply resultantNeZero_2 v (subEqOne_18 H hs' hm' hzmImpl hEmbedding_2 ht)
      rw [finrankBoundIdentity_55 v (valuationSubringMembership_10 H hzmImpl (hZM z hz)) (valuationSubringMembership_10 H htm ht'), h, sub_self]
    obtain ⟨hCoeffMemExpBound, hq₁⟩ := evalNeErase (fun t ↦ finrankBound v (pXImpl M K t)) (fun t ↦ finrankBound v (toKInProof M K t))
      (fun t ↦ finrankBound v (sumInProof M K t)) s₁ (hx hs₁ hm₁ (dependsOnInProof_15 z hz))
    obtain ⟨monicInProof_35, hq₂⟩ := evalNeErase (fun t ↦ finrankBound v (pXImpl M K t)) (fun t ↦ finrankBound v (toKInProof M K t))
      (fun t ↦ finrankBound v (sumInProof M K t)) s₂ (hx hs₂ hm₂ (hZNotMemLattice z hz))
    rw [hq₁, hq₂, div_pow, div_pow, mul_div_assoc', mul_div_assoc',
      div_eq_div_iff (pow_ne_zero _ hCoeffMemExpBound) (pow_ne_zero _ monicInProof_35)] at heq
    exact heq
  have hcard : Z.card ≤ 2 * (Z.image fun z ↦ finrankBound v (pXImpl M K z)).card :=
    cardLeImage_3 _ hZIdentity fun z hz z' hz' h ↦
      (finrankBoundIffLattice H (complexInProof_15 z hz) (hZM z hz) (complexInProof_15 z' hz') (hZM z' hz')).1 h
  have hSc : e * (2 * s₁.card + 2 * s₂.card + 1) < (Z.image fun z ↦ finrankBound v (pXImpl M K z)).card :=
    (Nat.mul_le_mul_right _ hExpIdentity_2).trans_lt (by omega)
  obtain ⟨hlm, hidImpl⟩ := lEqPow (monicInProof_23 _ _ _ s₁) (natDegreeEqCard_5 _ _ _ s₁)
    (monicInProof_17 _ s₁) (natDegreeEqCard_4 _ s₁) (monicInProof_23 _ _ _ s₂)
    (natDegreeEqCard_5 _ _ _ s₂) (monicInProof_17 _ s₂) (natDegreeEqCard_4 _ s₂) _ hSc
    fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      exact hkeyImpl z hz
  have hl : finrankBound v (B⁻¹ * C (toKInProof_3 M K s₁) (toKInProof_2 M K s₁)) ≠ 0 := by
    rcases htargetInProof with h | h
    · rw [← h, inv_mul_cancel₀ hB0, finrankBoundEqP]; exact one_ne_zero
    · rw [hlm, ← h, inv_mul_cancel₀ hB0, finrankBoundEqP]; exact one_ne_zero
  have htwo : (2 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    have h := resultantNeZero_2 v h2
    rw [finrankBoundEqIsLocalRing v ((v.mem_valuationSubring_iff _).2 h2.le)] at h
    exact (map_ofNat (IsLocalRing.residue v.valuationSubring) 2) ▸ h
  refine ⟨IsLocalRing.ResidueField v.valuationSubring, inferInstance, fun t ↦ finrankBound v (pXImpl M K t),
    fun t ↦ finrankBound v (toKInProof M K t), fun t ↦ finrankBound v (sumInProof M K t), e, _, he0, hl, htwo, ?_, ?_, ?_, ?_⟩
  · rw [← hlm] at hidImpl
    exact hidImpl
  · intro t ht u hu'
    exact finrankBoundIffLattice H (hu t ht).1 (hu t ht).2 (hu u hu').1 (hu u hu').2
  · intro t ht u hu' h
    have hp := corollariesEq_5 M K ((finrankBoundIffLattice H (hu t ht).1 (hu t ht).2 (hu u hu').1 (hu u hu').2).1 h)
    exact ⟨by simp only [toKInProof, hp], by simp only [sumInProof, hp]⟩
  · intro t ht
    exact finrankBoundDistinct H (hu t ht).1 (hu t ht).2

end Corollaries.LargeModPImage
