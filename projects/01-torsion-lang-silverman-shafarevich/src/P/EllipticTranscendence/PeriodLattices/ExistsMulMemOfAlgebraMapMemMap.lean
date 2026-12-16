import Mathlib
import P.EllipticTranscendence.PeriodLattices.PeriodPairLattice
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine2
import P.EllipticTranscendence.PeriodLattices.IsIntegral

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U

noncomputable section

example (l : ℂ) (P : (weierstrassCurveSubmodule l).toAffine.Point) : ((weierstrassCurveSubmodule l).toAffine⁄ℂ).Point := P

theorem tIdentity_12 (l : ℂ) (T : (weierstrassCurveSubmodule l).toAffine.Point) : IsogenyEstimates.V.toAffinePoint l ℂ T = T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

section matrixPowerSeries

variable (l : ℂ) (L : PeriodPair)

theorem subMemLattice (haddImpl : ∀ a b : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (a + b) =
      toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) a + toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) b) (a b : ℂ) :
    toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (a - b) = toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) a - toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) b := by
  have := haddImpl (a - b) b
  rw [sub_add_cancel] at this
  rw [this]; abel

theorem arrIdentityIdentity_2 (hkerImpl : ∀ z : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z = 0 ↔ z ∈ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) :
    ∃ h : (weierstrassCurveSubmodule l).toAffine.Nonsingular (periodPairWeierstrassP_2 L (arrIdentity l) z) (periodPairDerivWeierstrassP L z),
      toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z = .some _ _ h := by
  have hNeInProof : toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z ≠ 0 := fun h0 => hz ((hkerImpl z).mp h0)
  unfold toAffinePoint_17 at hNeInProof ⊢
  split_ifs at hNeInProof ⊢ with hc
  · exact ⟨hc.2, rfl⟩
  · exact absurd rfl hNeInProof

theorem pointSubmoduleEqArrIdentity (hkerImpl : ∀ z : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z = 0 ↔ z ∈ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) : pointSubmodule (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z) = periodPairWeierstrassP_2 L (arrIdentity l) z ∧
      IsogenyEstimates.V.pointSubmodule_2 (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z) = periodPairDerivWeierstrassP L z := by
  obtain ⟨h, e⟩ := arrIdentityIdentity_2 l L hkerImpl z hz
  rw [e]; exact ⟨rfl, rfl⟩

theorem periodPairEqZero_6 (w : ℂ) (hw : w ∈ L.lattice) : PeriodPair.derivWeierstrassP L (w / 2) = 0 := by
  have h1 := PeriodPair.derivWeierstrassP_sub_coe L (w / 2) ⟨w, hw⟩
  have h2 := PeriodPair.derivWeierstrassP_neg L (w / 2)
  have e : w / 2 - w = -(w / 2) := by ring
  simp only at h1
  rw [e, h2] at h1
  linear_combination -h1 / 2

theorem mulEqPow_26 (x : ℂ) (h : (weierstrassCurveSubmodule l).toAffine.Nonsingular x 0) :
    x * (x - 1) * (x - l) = 0 ∧ 3 * x ^ 2 - 2 * (1 + l) * x + l ≠ 0 := by
  rw [nonsingular_iff'] at h
  obtain ⟨he, hn⟩ := h
  rw [equation_iff] at he
  simp only [weierstrassCurveSubmodule, arrIdentity] at he hn
  refine ⟨by linear_combination -he, ?_⟩
  rcases hn with hn | hn
  · intro h0; apply hn; linear_combination -h0
  · simp at hn

theorem inrNeZero_2 (haddImpl : ∀ a b : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (a + b) =
      toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) a + toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) b)
    (hkerImpl : ∀ z : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z = 0 ↔ z ∈ L.lattice) : l ≠ 0 ∧ l ≠ 1 := by
  have mulMemOfReal : ∀ a b : ℚ, (a.den = 1 → False) ∨ (b.den = 1 → False) →
      ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) ∉ L.lattice := by
    intro a b hab hm
    rw [PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hm
    rcases hab with h | h
    · exact h hm.1
    · exact h hm.2
  have hden : ((1 : ℚ) / 2).den = 1 → False := by norm_num
  have hProdEqDerivation : ((-1 : ℚ) / 2).den = 1 → False := by norm_num
  have hden0Impl : ((0 : ℚ)).den = 1 := rfl
  set u1 : ℂ := ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂
  set primrecGtUnpair : ℂ := ((0 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂
  set wittVector : ℂ := ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂
  have n1 : u1 ∉ L.lattice := mulMemOfReal _ _ (Or.inl hden)
  have n2Impl : primrecGtUnpair ∉ L.lattice := mulMemOfReal _ _ (Or.inr hden)
  have toNNRealSubmodule : wittVector ∉ L.lattice := mulMemOfReal _ _ (Or.inl hden)
  have derivationMatrixGt : u1 - primrecGtUnpair ∉ L.lattice := by
    have := mulMemOfReal (1 / 2) (-1 / 2) (Or.inl hden); intro hm; apply this; convert hm using 1
    simp only [u1, primrecGtUnpair]; push_cast; ring
  have hWittVectorEqBy : u1 - wittVector ∉ L.lattice := by
    have := mulMemOfReal 0 (-1 / 2) (Or.inr hProdEqDerivation); intro hm; apply this; convert hm using 1
    simp only [u1, wittVector]; push_cast; ring
  have hWittVectorEqBy_2 : primrecGtUnpair - wittVector ∉ L.lattice := by
    have := mulMemOfReal (-1 / 2) 0 (Or.inl hProdEqDerivation); intro hm; apply this; convert hm using 1
    simp only [primrecGtUnpair, wittVector]; push_cast; ring
  have y0Impl : ∀ u : ℂ, u ∉ L.lattice → (∃ w ∈ L.lattice, u = w / 2) → periodPairDerivWeierstrassP L u = 0 := by
    rintro u - ⟨w, hw, rfl⟩
    simp [periodPairDerivWeierstrassP, periodPairEqZero_6 L w hw]
  have expBound_6 : ∃ w ∈ L.lattice, u1 = w / 2 := ⟨L.ω₁, L.ω₁_mem_lattice, by simp [u1]; ring⟩
  have expBound_7 : ∃ w ∈ L.lattice, primrecGtUnpair = w / 2 := ⟨L.ω₂, L.ω₂_mem_lattice, by simp [primrecGtUnpair]; ring⟩
  have existsElimAlgebraicIndependent : ∃ w ∈ L.lattice, wittVector = w / 2 :=
    ⟨L.ω₁ + L.ω₂, add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice, by simp [wittVector]; ring⟩
  have pt : ∀ u : ℂ, u ∉ L.lattice → (∃ w ∈ L.lattice, u = w / 2) →
      periodPairWeierstrassP_2 L (arrIdentity l) u * (periodPairWeierstrassP_2 L (arrIdentity l) u - 1) * (periodPairWeierstrassP_2 L (arrIdentity l) u - l) = 0 ∧
      3 * periodPairWeierstrassP_2 L (arrIdentity l) u ^ 2 - 2 * (1 + l) * periodPairWeierstrassP_2 L (arrIdentity l) u + l ≠ 0 := by
    intro u hu hw
    obtain ⟨h, -⟩ := arrIdentityIdentity_2 l L hkerImpl u hu
    rw [y0Impl u hu hw] at h
    exact mulEqPow_26 l _ h
  have dist : ∀ u v : ℂ, u ∉ L.lattice → v ∉ L.lattice → u - v ∉ L.lattice →
      (∃ w ∈ L.lattice, u = w / 2) → (∃ w ∈ L.lattice, v = w / 2) →
      periodPairWeierstrassP_2 L (arrIdentity l) u ≠ periodPairWeierstrassP_2 L (arrIdentity l) v := by
    intro u v hu hvImpl huv hwu hwv he
    apply huv
    rw [← hkerImpl, subMemLattice l L haddImpl]
    obtain ⟨h1, e1⟩ := arrIdentityIdentity_2 l L hkerImpl u hu
    obtain ⟨h2, e2⟩ := arrIdentityIdentity_2 l L hkerImpl v hvImpl
    rw [e1, e2, sub_eq_zero]
    simp only [y0Impl u hu hwu, y0Impl v hvImpl hwv] at h1 h2 ⊢
    congr 1
  obtain ⟨p1, q1Impl⟩ := pt u1 n1 expBound_6
  obtain ⟨p2, q2Impl⟩ := pt primrecGtUnpair n2Impl expBound_7
  obtain ⟨p3Impl, q3Impl⟩ := pt wittVector toNNRealSubmodule existsElimAlgebraicIndependent
  have genMulMembership := dist u1 primrecGtUnpair n1 n2Impl derivationMatrixGt expBound_6 expBound_7
  have hMulDivMulLeftIdentity := dist u1 wittVector n1 toNNRealSubmodule hWittVectorEqBy expBound_6 existsElimAlgebraicIndependent
  have hDistIdentity_14 := dist primrecGtUnpair wittVector n2Impl toNNRealSubmodule hWittVectorEqBy_2 expBound_7 existsElimAlgebraicIndependent
  generalize periodPairWeierstrassP_2 L (arrIdentity l) u1 = x1 at *
  generalize periodPairWeierstrassP_2 L (arrIdentity l) primrecGtUnpair = x2Impl at *
  generalize periodPairWeierstrassP_2 L (arrIdentity l) wittVector = powBoundInProof_2 at *
  constructor
  · rintro rfl
    have c : ∀ x : ℂ, x * (x - 1) * (x - 0) = 0 → 3 * x ^ 2 - 2 * (1 + 0) * x + 0 ≠ 0 → x = 1 := by
      intro x hx hx'
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · exact absurd (by rw [hx]; ring) hx'
        · linear_combination hx
      · exact absurd (by rw [sub_zero] at hx; rw [hx]; ring) hx'
    exact genMulMembership ((c x1 p1 q1Impl).trans (c x2Impl p2 q2Impl).symm)
  · rintro rfl
    have c : ∀ x : ℂ, x * (x - 1) * (x - 1) = 0 → 3 * x ^ 2 - 2 * (1 + 1) * x + 1 ≠ 0 → x = 0 := by
      intro x hx hx'
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · exact hx
        · exact absurd (by rw [sub_eq_zero.mp hx]; ring) hx'
      · exact absurd (by rw [sub_eq_zero.mp hx]; ring) hx'
    exact genMulMembership ((c x1 p1 q1Impl).trans (c x2Impl p2 q2Impl).symm)

def toAffinePoint_21 (haddImpl : ∀ a b : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (a + b) =
      toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) a + toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) b) : ℂ →+ (weierstrassCurveSubmodule l).toAffine.Point :=
  AddMonoidHom.mk' (toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l)) haddImpl

variable (L' : PeriodPair)

theorem arrIdentityEqLattice (haddImpl : ∀ a b : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (a + b) =
      toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) a + toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) b) :
    addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l) = L'.lattice.toAddSubgroup.map (toAffinePoint_21 l L haddImpl) := by
  unfold addSubgroupToAffine_2
  have : toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) '' (L'.lattice : Set ℂ) =
      ((L'.lattice.toAddSubgroup.map (toAffinePoint_21 l L haddImpl) : AddSubgroup _) : Set _) := by
    rw [AddSubgroup.coe_map]; rfl
  rw [this, AddSubgroup.closure_eq]

theorem arrIdentityIffLattice_3 (haddImpl : ∀ a b : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (a + b) =
      toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) a + toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) b) (T : (weierstrassCurveSubmodule l).toAffine.Point) :
    T ∈ addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l) ↔ ∃ w ∈ L'.lattice, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) w = T := by
  rw [arrIdentityEqLattice l L L' haddImpl, AddSubgroup.mem_map]
  rfl

theorem exists_mul_mem_of_algebraMap_mem_map (hlength : L.lattice ≤ L'.lattice) :
    ∃ d : ℕ, 0 < d ∧ ∀ w ∈ L'.lattice, (d : ℂ) * w ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hlength L.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (hlength L.ω₂_mem_lattice)
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, e]
  have h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ := by simp [M, hab]
  have h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ := by simp [M, hce]
  have hd := matrixNeZero_3 L L' M h0 h1
  have hm := detMemLattice L L' M h0 h1 1 one_ne_zero M (fun i j => by simp)
  refine ⟨M.det.natAbs, Int.natAbs_pos.mpr hd, fun w hw => ?_⟩
  have := hm w hw
  rw [one_mul] at this
  rcases Int.natAbs_eq M.det with h | h
  · have e1 : ((M.det.natAbs : ℕ) : ℂ) = ((M.det : ℤ) : ℂ) := by
      rw [← Int.cast_natCast]; congr 1; omega
    rw [e1]; exact this
  · have e1 : ((M.det.natAbs : ℕ) : ℂ) = -((M.det : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
    rw [e1, neg_mul]; exact L.lattice.neg_mem this

theorem arrIdentityIffLattice_2 (haddImpl : ∀ a b : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (a + b) =
      toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) a + toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) b)
    (hkerImpl : ∀ z : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z = 0 ↔ z ∈ L.lattice) (a b : ℂ) :
    toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) a = toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) b ↔ a - b ∈ L.lattice := by
  rw [← hkerImpl, subMemLattice l L haddImpl, sub_eq_zero]

theorem arrIdentity_2 (haddImpl : ∀ a b : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (a + b) =
      toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) a + toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) b)
    (hkerImpl : ∀ z : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z = 0 ↔ z ∈ L.lattice) (hlength : L.lattice ≤ L'.lattice) :
    Finite (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l)) := by
  obtain ⟨d, hd, hdm⟩ := exists_mul_mem_of_algebraMap_mem_map L L' hlength
  have hsub : (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l) : Set _) ⊆
      (fun p : ℕ × ℕ => toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) ((p.1 : ℂ) * L'.ω₁ + (p.2 : ℂ) * L'.ω₂)) ''
        ((Finset.range d ×ˢ Finset.range d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro T hT
    obtain ⟨w, hw, rfl⟩ := (arrIdentityIffLattice_3 l L L' haddImpl T).mp hT
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    refine ⟨((m % d).toNat, (n % d).toNat), ?_, ?_⟩
    · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      have a1 := Int.emod_lt_of_pos m hd'
      have a2 := Int.emod_lt_of_pos n hd'
      have b1Impl := Int.emod_nonneg m (show (d : ℤ) ≠ 0 by omega)
      have b2Impl := Int.emod_nonneg n (show (d : ℤ) ≠ 0 by omega)
      constructor <;> omega
    · simp only
      rw [arrIdentityIffLattice_2 l L haddImpl hkerImpl]
      have em : (((m % d).toNat : ℕ) : ℂ) = ((m % d : ℤ) : ℂ) := by
        rw [← Int.cast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have en : (((n % d).toNat : ℕ) : ℂ) = ((n % d : ℤ) : ℂ) := by
        rw [← Int.cast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      rw [em, en]
      have := hdm ((-(m / d) : ℤ) * L'.ω₁ + (-(n / d) : ℤ) * L'.ω₂)
        (PeriodPair.mem_lattice.mpr ⟨_, _, rfl⟩)
      convert this using 1
      have hm' : ((m % d : ℤ) : ℂ) = (m : ℂ) - (d : ℂ) * ((m / d : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      have hn' : ((n % d : ℤ) : ℂ) = (n : ℂ) - (d : ℂ) * ((n / d : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      rw [hm', hn']; push_cast; ring
  exact Set.finite_coe_iff.mpr (((Finset.range d ×ˢ Finset.range d).finite_toSet.image _).subset hsub)

open Classical in
def rep (T : (weierstrassCurveSubmodule l).toAffine.Point) : ℂ :=
  if h : ∃ w ∈ L'.lattice, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) w = T then h.choose else 0

theorem repEqT (haddImpl : ∀ a b : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (a + b) =
      toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) a + toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) b) (T : (weierstrassCurveSubmodule l).toAffine.Point)
    (hT : T ∈ addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l)) :
    rep l L L' T ∈ L'.lattice ∧ toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (rep l L L' T) = T := by
  have h := (arrIdentityIffLattice_3 l L L' haddImpl T).mp hT
  unfold rep
  rw [dif_pos h]
  exact h.choose_spec

theorem aEqToFinset (haddImpl : ∀ a b : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) (a + b) =
      toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) a + toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) b)
    (hkerImpl : ∀ z : ℂ, toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) z = 0 ↔ z ∈ L.lattice) (hlength : L.lattice ≤ L'.lattice)
    (hfin : (addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l) : Set (weierstrassCurveSubmodule l).toAffine.Point).Finite)
    (F : ℂ → ℂ) (a : ℂ) (hF : HasSum (fun w : L'.lattice => F w) a) :
    a = ∑ T ∈ hfin.toFinset, ∑' u : L.lattice, F (rep l L L' T + u) := by
  classical
  have h1 := hF.tsum_fiberwise (fun w : L'.lattice => toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) w)
  have hG : ∀ T, (∑' b : (fun w : L'.lattice => toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) w) ⁻¹' {T}, F b) =
      if T ∈ addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l) then ∑' u : L.lattice, F (rep l L L' T + u) else 0 := by
    intro T
    split_ifs with hT
    · obtain ⟨hw, hψ⟩ := repEqT l L L' haddImpl T hT
      let e : L.lattice ≃ ((fun w : L'.lattice => toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) w) ⁻¹' {T}) :=
        { toFun := fun u => ⟨⟨rep l L L' T + u, L'.lattice.add_mem hw (hlength u.2)⟩, by
              simp only [Set.mem_preimage, Set.mem_singleton_iff]
              rw [haddImpl, hψ, (hkerImpl _).mpr u.2, add_zero]⟩
          invFun := fun b => ⟨(b : ℂ) - rep l L L' T, by
              rw [← arrIdentityIffLattice_2 l L haddImpl hkerImpl, hψ]
              exact b.2⟩
          left_inv := fun u => by ext; simp
          right_inv := fun b => by ext; simp }
      rw [← e.tsum_eq]
      rfl
    · have : IsEmpty ((fun w : L'.lattice => toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) w) ⁻¹' {T}) :=
        ⟨fun b => hT ((arrIdentityIffLattice_3 l L L' haddImpl T).mpr ⟨b.1.1, b.1.2, b.2⟩)⟩
      exact tsum_empty
  have h2 : HasSum (fun T => if T ∈ addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l) then
      ∑' u : L.lattice, F (rep l L L' T + u) else 0) a := by
    have hfunImpl : (fun T => if T ∈ addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l) then
        ∑' u : L.lattice, F (rep l L L' T + u) else 0) =
        fun c => ∑' b : (fun w : L'.lattice => toAffinePoint_17 L (arrIdentity l) (weierstrassCurveSubmodule l) w) ⁻¹' {c}, F b :=
      funext fun T => (hG T).symm
    rw [hfunImpl]; exact h1
  have h3 : HasSum (fun T =>
      if T ∈ addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l) then ∑' u : L.lattice, F (rep l L L' T + u) else 0)
      (∑ T ∈ hfin.toFinset, if T ∈ addSubgroupToAffine_2 L L' (arrIdentity l) (weierstrassCurveSubmodule l) then
        ∑' u : L.lattice, F (rep l L L' T + u) else 0) :=
    hasSum_sum_of_ne_finset_zero (fun T hT => by rw [if_neg]; simpa using hT)
  rw [h2.unique h3]
  apply Finset.sum_congr rfl
  intro T hT
  rw [if_pos (by simpa using hT)]

omit L' in
theorem latticeEqPeriodPair_3 (z w : ℂ) :
    ∑' u : L.lattice, (1 / (z - (w + u)) ^ 2 - 1 / (w + u) ^ 2) =
      PeriodPair.weierstrassP L (z - w) - PeriodPair.weierstrassP L w := by
  have h1 := L.hasSum_weierstrassP (z - w)
  have h2 := L.hasSum_weierstrassP (-w)
  have h3 := h1.sub h2
  rw [PeriodPair.weierstrassP_neg] at h3
  have hfunImpl : (fun u : L.lattice => (1 / (z - (w + u)) ^ 2 - 1 / (w + u) ^ 2)) =
      fun b : L.lattice => 1 / (z - w - b) ^ 2 - 1 / (b : ℂ) ^ 2 - (1 / (-w - b) ^ 2 - 1 / (b : ℂ) ^ 2) := by
    funext u
    have e1 : z - (w + u) = z - w - u := by ring
    have e2 : (w + (u : ℂ)) ^ 2 = (-w - u) ^ 2 := by ring
    rw [e1, e2]
    ring
  rw [hfunImpl]
  exact h3.tsum_eq

omit L' in
theorem latticeEqPeriodPair_2 (z w : ℂ) :
    ∑' u : L.lattice, (-2 / (z - (w + u)) ^ 3) = PeriodPair.derivWeierstrassP L (z - w) := by
  have h1 := L.hasSum_derivWeierstrassP (z - w)
  have hfunImpl : (fun u : L.lattice => (-2 / (z - (w + u)) ^ 3)) =
      fun b : L.lattice => -2 / (z - w - b) ^ 3 := by
    funext u; rw [sub_sub]
  rw [hfunImpl]
  exact h1.tsum_eq

end matrixPowerSeries

end

end IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory
